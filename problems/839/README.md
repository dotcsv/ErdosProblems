# #839 · Consecutive sums

[All problems](../../README.md) · [Español](README.es.md) · [Original question](https://www.erdosproblems.com/839) · [EPAD](https://erdosproblemaday.com/problem/839)

Start a list with 2, 3 and 4. You cannot add 5 next, since 2 + 3 = 5. You can add 6, since the only sums of neighbouring blocks are 5, 7 and 9. If you keep avoiding sums of consecutive earlier entries, must the list become sparse at some scales?

## Where we stand

Two bounds verified. Neither settles whether lower natural density or logarithmic density must vanish.

### Attempts and reviews

| Reviewed | Submission | EPAD verdict |
|---|---|---|
| 2026-12-18 | Harmonic and finite upper bounds for sets avoiding consecutive sums | 🟢 [VERIFIED · u73rwx](https://erdosproblemaday.com/submission/u73rwx) |
| 2026-12-18 | Almost logarithmic reciprocal growth for sequences avoiding consecutive sums | 🟢 [VERIFIED · 7beev2](https://erdosproblemaday.com/submission/7beev2) |

[Colour guide](../../README.md#how-to-read-the-colours) · Each verdict covers the linked submission.

## Evidence and scope

**Two partial results.** One infinite sequence has reciprocal sum at least $(\log x)\exp(-C\sqrt{\log\log x})$ for all sufficiently large $x$. The upper bounds give upper logarithmic density at most $9/14$ and upper natural density at most $22783/34560$. Whether the densities must vanish remains unresolved here.

[Construction](7beev2/submission.md) · [Upper bounds](u73rwx/submission.md) · [Certificate checker](u73rwx/verify.py)

From the repository root with Python 3.9+ and CaDiCaL 2.1.2 on PATH, run

```sh
cd problems/839/u73rwx
python3 -I -B -O verify.py cadical
```

The checker generates four finite SAT instances and validates the contradiction certificates. Compare the output with [the recorded run](u73rwx/verify.txt). The manuscripts explain the mathematical reductions.
