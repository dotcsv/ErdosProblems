# #839 · Sequences avoiding consecutive sums

[Problem statement](https://www.erdosproblems.com/839) · [Public tracker](https://erdosproblemaday.com/problem/839)

**Two partial results.** One infinite sequence has reciprocal sum at least $(\log x)\exp(-C\sqrt{\log\log x})$ for all sufficiently large $x$. The upper bounds give upper logarithmic density at most $9/14$ and upper natural density at most $22783/34560$. Whether the densities must vanish remains unresolved here.

[Construction](7beev2/submission.md) · [Upper bounds](u73rwx/submission.md) · [Certificate checker](u73rwx/verify.py)

From the repository root with Python 3.9+ and CaDiCaL 2.1.2 on PATH, run

```sh
cd problems/839/u73rwx
python3 -I -B -O verify.py cadical
```

The checker generates four finite SAT instances and validates the contradiction certificates. Compare the output with [the recorded run](u73rwx/verify.txt). The manuscripts explain the mathematical reductions.

## Public record

| Manuscript | EPAD review |
|---|---|
| Harmonic and finite upper bounds for sets avoiding consecutive sums | [VERIFIED · u73rwx](https://erdosproblemaday.com/submission/u73rwx) |
| Almost logarithmic reciprocal growth for sequences avoiding consecutive sums | [VERIFIED · 7beev2](https://erdosproblemaday.com/submission/7beev2) |
