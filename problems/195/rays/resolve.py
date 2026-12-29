"""Check the finite cut lemma by binary resolution and weakening.

Generate the admissible clauses directly from the combinatorics. Read each
antecedent list backwards, without assuming the negation of the target or
using unit propagation. Python standard library only.
"""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path


def admitted():
    # P[x,y] means that x precedes y. Here x < y throughout.
    P = {(x, y): 181*x + y + 1 for x, y in combinations(range(181), 2)}
    for x in range(22):
        for y in range(45, 181):
            yield "cut", (P[x, y],)

    # Every pair splits at one of these eight levels. The bit specifies
    # which child must be chosen if the larger index y comes first.
    for level in range(8):
        q = 2 ** level
        for r in range(q):
            bit = 181**2 + q + r
            lower = range(r, 181, 2*q)
            upper = range(r + q, 181, 2*q)
            for xs, ys, direction in [(lower, upper, bit), (upper, lower, -bit)]:
                for x in xs:
                    for y in ys:
                        if 10*y > 21*x:
                            yield "choice", (P[x, y], direction)

    for d in range(1, 61):
        for x in range(181 - 3*d):
            chain = tuple(P[x + i*d, x + (i+1)*d] for i in range(3))
            yield "progression", chain
            yield "progression", tuple(-p for p in chain)
    for x, y, z in combinations(range(181), 3):
        u, v, w = P[x, y], P[y, z], P[x, z]
        yield "transitivity", (-u, -v, w)
        yield "transitivity", (u, v, -w)


def literals(row):
    if type(row) is not list or any(type(p) is not int or p == 0 for p in row):
        raise ValueError("invalid literal")
    if len(set(map(abs, row))) != len(row):
        raise ValueError("repeated variable")
    return frozenset(row)


def verify(data):
    axioms, steps = data
    rows = [literals(c) for c in axioms]
    missing = set(rows)
    counts = Counter()
    for name, row in admitted():
        clause = frozenset(row)
        if clause in missing:
            missing.remove(clause)
            counts[name] += 1
    if missing:
        raise ValueError(f"unrecognized axiom {next(iter(missing))}")

    resolutions = weakenings = 0
    for conclusion, indices in steps:
        target = literals(conclusion)
        if (type(indices) is not list or not indices or
                any(type(i) is not int or not 0 <= i < len(rows) for i in indices)):
            raise ValueError("invalid antecedents")
        D = rows[indices[-1]]
        for i in reversed(indices[:-1]):
            C = rows[i]
            # Require a unique complementary pair. Remove it and take
            # the disjunction of the remaining literals.
            p, = (p for p in C if -p in D)
            D = (C - {p}) | (D - {-p})
            resolutions += 1
        if not D <= target:
            raise ValueError(f"unproved clause at index {len(rows)}")
        weakenings += D < target
        rows.append(target)
    if not steps or rows[-1]:
        raise ValueError("missing empty clause")
    return dict(counts), len(axioms), len(steps), resolutions, weakenings


if __name__ == "__main__":
    path = Path(__file__).with_name("certificate.json")
    print(verify(json.loads(path.read_text(encoding="utf-8"))))
