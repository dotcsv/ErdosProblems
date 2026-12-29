"""Check the finite cut lemma by unit propagation. Python standard library only."""
from collections import Counter
from fractions import Fraction
import json
from pathlib import Path


N = 180
BASE = N + 1
BIT = BASE**2


def require(test, error):
    if not test:
        raise ValueError(error)


def comparison(lit):
    x, y = divmod(abs(lit) - 1, BASE)
    require(0 <= x < y <= N, "invalid comparison identifier")
    return (x, y) if lit > 0 else (y, x)


def axiom(row):
    # Positive comparison identifiers put the smaller index first.
    bits = [x for x in row if abs(x) > BIT]
    pairs = [comparison(x) for x in row if abs(x) <= BIT]
    if bits:
        require(len(bits) == len(pairs) == 1, "invalid choice clause")
        x, y = pairs[0]
        require(x < y and 10*y > 21*x, "invalid inversion threshold")
        q = 1
        while x % (2*q) == y % (2*q):
            q *= 2
        # The positive bit chooses the child with residue r+q modulo 2q.
        bit = BIT + q + (y % q)
        require(bits[0] == (bit if y % (2*q) >= q else -bit), "wrong child")
        return "choice"
    if len(pairs) == 1:
        x, y = pairs[0]
        require(x <= 21 and y >= 45, "invalid cut")
        return "cut"
    require(len(pairs) == 3, "unexpected clause length")
    vertices = sorted({v for pair in pairs for v in pair})
    if len(vertices) == 3:
        # Falsifying the three literals would give a directed cycle.
        require(sorted(x for x, _ in pairs) == sorted(y for _, y in pairs) == vertices,
                "invalid transitivity clause")
        return "transitivity"
    require(len(vertices) == 4, "wrong vertex count")
    a, b, c, d = vertices
    require(b-a == c-b == d-c, "not an arithmetic progression")
    forward = {(a, b), (b, c), (c, d)}
    require(set(pairs) in (forward, {(y, x) for x, y in forward}),
            "invalid progression orientation")
    return "progression"


def clause(row):
    require(type(row) is list and all(type(x) is int and x != 0 for x in row),
            "invalid literal")
    require(len({abs(x) for x in row}) == len(row), "repeated variable")
    return row


def verify(data):
    axioms, derived = data
    counts = Counter(axiom(clause(c)) for c in axioms)
    rows = list(axioms)
    used = 0
    for target, refs in derived:
        known = {-x for x in clause(target)}
        require(type(refs) is list and refs, "missing antecedents")
        for k, i in enumerate(refs):
            require(type(i) is int and 0 <= i < len(rows), "bad antecedent index")
            remaining = [z for z in rows[i] if -z not in known]
            if k + 1 == len(refs):
                require(not remaining, "no conflict")
            else:
                require(len(remaining) == 1, "no unit")
                known.add(remaining[0])
            used += 1
        rows.append(target)
    require(bool(derived) and rows[-1] == [], "missing empty clause")
    return dict(sorted(counts.items())), len(axioms), len(derived), used


def check_constants():
    # Separate exact arithmetic checks for the expansion argument.
    c = Fraction(21, 10)
    lam = [Fraction(t, 1000) for t in (2120, 2135, 2160, 2220, 2340, 2600, 3200, 4800)]
    lo, hi = Fraction(473, 10000), Fraction(475, 10000)
    require(hi * Fraction(2101, 100) < Fraction(998, 1000) < 1, "low endpoint")
    require(45 * lo == Fraction(21285, 10000) > lam[0], "high endpoint")
    require(hi * Fraction(18001, 100) < Fraction(8551, 1000) < 9, "window size")
    margin = min(x*x/c - y for x, y in zip(lam, lam[1:]))
    require(margin > 0 and max(lam[:-1]) < 2*c < lam[-1], "expansion constants")
    return margin


if __name__ == "__main__":
    path = Path(__file__).with_name("certificate.json")
    print(verify(json.loads(path.read_text(encoding="utf-8"))))
    print("Minimum expansion margin =", check_constants())
