"""Finite checks for the review addendum to Erdős #1192 (32s2ce).

Run with Python 3.10+ and no third-party packages.  This file examines two
conics in dimension three over small prime fields.  It checks the numerical
path and counts rational triples.  It does not compute geometric monodromy,
verify the twist on the joint component, or prove an asymptotic estimate.
"""

from collections import Counter
from itertools import combinations, permutations, product
from math import factorial


def require(ok, message):
    if not ok:
        raise ValueError(message)


def determinant(a, b, c):
    return (a[0] * (b[1] * c[2] - b[2] * c[1])
            - a[1] * (b[0] * c[2] - b[2] * c[0])
            + a[2] * (b[0] * c[1] - b[1] * c[0]))


def transport(word, gap=None):
    """Return labels in final positions. With a gap this encodes p_b^{-1}."""
    row = list(range(4))
    for j in word:
        if gap not in (j, j + 1):
            row[j], row[j + 1] = row[j + 1], row[j]
    return tuple(row)


def path_check():
    """r=3, d=1. Check all possible Frobenius permutations on four labels."""
    identity = tuple(range(4))
    b0, b1 = [0, 1] * 3, [1, 2] * 3
    c0, c3 = (b0 + [2]) * 2, (b1 + [0]) * 2
    for gap, loop in ((0, c0), (3, c3)):
        require(transport(loop) == identity, "three-cycle does not close")
        for b in identity:
            moved = sum(i != v for i, v in enumerate(transport(loop, b)))
            require(moved == (3 if b == gap else 0), "unexpected loop support")
    checked = 0
    for final in permutations(identity):
        row, word = list(identity), []
        for i, v in enumerate(final):
            j = row.index(v)
            while j > i:
                word.append(j - 1)
                row[j - 1], row[j] = row[j], row[j - 1]
                j -= 1
        for b, loop in ((1, b1), (2, b0), (0, c0), (3, c3)):
            if transport(word, b) == identity:
                word.extend(loop)
        require(transport(word) == final, "wrong final ordering")
        for b in identity:
            p = transport(word, b)
            require(p[b] == b and set(p[:b]) == set(range(b)), "gap crossed")
            require(p != identity, "fixed singleton partition")
        checked += 1
    return checked


class Torus:
    """F_p^4 or F_{p^2} x F_{p^2}, modulo the diagonal F_p^*."""

    def __init__(self, p, paired):
        self.p = p
        self.delta = (next(d for d in range(2, p) if pow(d, (p - 1) // 2, p) == p - 1)
                      if paired else None)
        self.one = (1, 0, 1, 0) if paired else (1, 1, 1, 1)

    def mul(self, x, y):
        p, d = self.p, self.delta
        if d is None:
            return tuple(a * b % p for a, b in zip(x, y))
        a, b, c, e = x
        f, g, h, j = y
        return ((a * f + d * b * g) % p, (a * g + b * f) % p,
                (c * h + d * e * j) % p, (c * j + e * h) % p)

    def inverse(self, x):
        p, d = self.p, self.delta
        if d is None:
            return tuple(pow(a, -1, p) for a in x) if all(x) else None
        out = []
        for a, b in (x[:2], x[2:]):
            norm = (a * a - d * b * b) % p
            if norm == 0:
                return None
            inv = pow(norm, -1, p)
            out.extend((a * inv % p, -b * inv % p))
        return tuple(out)

    def key(self, x):
        scale = pow(next(a for a in x if a), -1, self.p)
        return tuple(a * scale % self.p for a in x)

    def tangent(self, x):
        # Linear coordinates on A / F_p*1, used after logarithmic differentiation.
        a, b, c, e = x
        return (b - a, c - a, e - a) if self.delta is None else (b, c - a, e)

    def targets(self):
        p = self.p
        if self.delta is None:
            return {(1, b, c, e) for b, c, e in product(range(1, p), repeat=3)}
        first = [(1, b) for b in range(p)] + [(0, 1)]
        return {(a, b, c, e) for a, b in first
                for c, e in product(range(p), repeat=2) if c or e}


def coefficients(group, pairs):
    """Return the coefficients of the vector-valued homogeneous quadratic."""
    d = group.delta
    if d is None:
        roots = [(a, 0) for pair in pairs for a in pair]
        linear = tuple(-a - b for a, b in pairs)
        const = tuple(a * b for a, b in pairs)
    else:
        # w^2 = d. The split roots are a+w, b+w and their conjugates.
        roots = [(a, sign) for pair in pairs[:2] for a in pair for sign in (-1, 1)]
        linear = tuple(x for a, b in pairs[:2] for x in (-a - b, -2))
        const = tuple(x for a, b in pairs[:2] for x in (a * b + d, a + b))
    require(len({(a % group.p, b % group.p) for a, b in roots}) == 8,
            "the four split coordinate sections must be simple and disjoint")
    cols = list(zip(group.one, linear, const))
    require(any(determinant(*minor) % group.p for minor in combinations(cols, 3)),
            "the three coefficient vectors must span a plane projectively")
    return group.one, linear, const


def cross_ratios(p, pairs):
    # For the two specified sections, swapping the points in a pair inverts
    # the ratio. In paired coordinates all four roots share the shift +w.
    (a, b), (c, e) = pairs[:2]
    lam = (a - c) * (b - e) * pow((a - e) * (b - c), -1, p) % p
    return {lam, pow(lam, -1, p)}


def conic(group, pairs):
    p = group.p
    quadratics = list(zip(*coefficients(group, pairs)))
    slots = {1: [], -1: []}
    for t in [None, *range(p)]:
        if t is None:  # Infinity, in the local parameter 1/t.
            x = tuple(a % p for a, b, c in quadratics)
            dx = tuple(b % p for a, b, c in quadratics)
        else:
            x = tuple((a * t * t + b * t + c) % p for a, b, c in quadratics)
            dx = tuple((2 * a * t + b) % p for a, b, c in quadratics)
        inv = group.inverse(x)
        if inv is None:
            continue
        require(group.mul(x, inv) == group.one, "incorrect inverse")
        tangent = group.tangent(group.mul(dx, inv))
        require(any(v % p for v in tangent), "singular projective parametrization")
        slots[1].append((x, tangent))
        slots[-1].append((inv, tuple(-v for v in tangent)))
    expected = p - 7 if group.delta is None else p + 1
    for points in slots.values():
        require(len(points) == len({group.key(x) for x, _ in points}) == expected,
                "unexpected number of rational torus points")
    return slots


def image(group, slots, signs, translate):
    require(group.inverse(translate) is not None, "translate is not a unit")
    choices = [slot[sign] for slot, sign in zip(slots, signs)]
    counts, simple = Counter(), Counter()
    critical = set()
    for (x, dx), (y, dy), (z, dz) in product(*choices):
        val = group.mul(group.mul(x, y), group.mul(z, translate))
        target = group.key(val)
        counts[target] += 1
        if determinant(dx, dy, dz) % group.p:
            simple[target] += 1
        else:
            critical.add(target)
    b = signs.count(-1)
    limit = factorial(b) * factorial(3 - b) * 2**3
    require(max(simple.values(), default=0) <= limit, "too many simple preimages")
    require(sum(counts.values()) == len(choices[0]) * len(choices[1]) * len(choices[2]),
            "a triple was lost")
    return set(counts), max(simple.values(), default=0), len(critical)


def run(p, paired):
    group = Torus(p, paired)
    pairs_a = ((0, 1), (2, 3), (4, 5), (6, 7))
    pairs_b = ((0, 2), (1, 3), (4, 6), (5, 7))
    require(cross_ratios(p, pairs_a).isdisjoint(cross_ratios(p, pairs_b)),
            "the chosen sections do not distinguish these conics")
    a, b = conic(group, pairs_a), conic(group, pairs_b)
    targets = group.targets()
    expected = (p + 1) * (p**2 - 1) if paired else (p - 1)**3
    require(len(targets) == expected, "wrong torus size")
    u, su, cu = image(group, (a, a, b), (1, -1, 1), group.one)
    v, sv, cv = image(group, (a, b, b), (1, -1, -1), (1, 2, 3, 4))
    require(u <= targets and v <= targets, "invalid target")
    missing = len(targets - u - v)
    require(missing == expected - len(u) - len(v) + len(u & v),
            "common complement count disagrees")
    print(p, "paired" if paired else "split", group.delta or "-",
          len(a[1]), expected, len(u), len(v), missing, su, sv, cu, cv, sep="\t")


if __name__ == "__main__":
    print("Numerical paths for all label permutations checked:", path_check())
    print("p mode delta points M hit1 hit2 missed maxSimple1 maxSimple2 critical1 critical2")
    for prime in (17, 23, 29, 37):
        for use_pair in (False, True):
            run(prime, use_pair)
