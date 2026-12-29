"""Finite integer and rational checks for quadratic agreement (Python 3.9+).

Run with python3 -B exact.py.  No external packages or data files are needed.
These tests can detect errors in the finite identities.  They do not prove
asymptotic estimates, settle the unrestricted problem, or test a bound on n.
"""

from fractions import Fraction
from functools import cache
from math import gcd, lcm, prod


@cache
def prime_powers(n):
    """Pairs (p, p**k) with p**k exactly dividing n, for the small test moduli."""
    factors = []
    for p in range(2, n + 1):
        m = 1
        while n % p == 0:
            n //= p
            m *= p
        if m > 1:
            factors.append((p, m))
        if n == 1:
            break
    return tuple(factors)


@cache
def tau(n):
    return sum(n % i == 0 for i in range(1, n + 1))


@cache
def phi(n):
    return sum(gcd(i, n) == 1 for i in range(1, n + 1))


def moebius(n):
    factors = prime_powers(n)
    if any(p != m for p, m in factors):
        return 0
    return (-1) ** len(factors)


def divide_exact(a, b):
    """Divide by a monic polynomial. Coefficients in ascending degree."""
    assert b[-1] == 1
    r = list(a)
    out = [0] * (len(a) - len(b) + 1)
    for i in reversed(range(len(out))):
        out[i] = r[i + len(b) - 1]
        if out[i]:
            for j, c in enumerate(b):
                r[i + j] -= out[i] * c
    assert not any(r)
    return tuple(out)


@cache
def cyclotomic(q):
    poly = [-1] + [0] * (q - 1) + [1]
    for g in range(1, q):
        if q % g == 0:
            poly = divide_exact(poly, cyclotomic(g))
    return tuple(poly)


@cache
def unit_inverses(q):
    return [(u, pow(u, -1, q)) for u in range(q) if gcd(u, q) == 1]


def check_hyperbola(q):
    """Section 5, hyperbola identity, including zero frequencies and modulus 1.

    A sum of q-th roots of unity is encoded by a polynomial: coefficient r
    counts occurrences of exp(2 pi i r/q). Equality of two such sums is
    equivalent to divisibility of their difference by Phi_q.
    """
    pairs = [[] for _ in range(q)]
    for x in range(q):
        for y in range(q):
            pairs[(x * y) % q].append((x, y))
    poly = cyclotomic(q)
    deg = len(poly) - 1
    lower = [(i, c) for i, c in enumerate(poly[:-1]) if c]
    for a in range(q):
        for b in range(q):
            common = gcd(q, a, b)
            divisors = [g for g in range(1, common + 1) if common % g == 0]
            for D in range(q):
                v = [0] * q
                for x, y in pairs[D]:
                    v[(a * x + b * y) % q] += 1
                for g in divisors:
                    c = -(a // g) * (b // g)
                    for w, inv in unit_inverses(q // g):
                        v[(g * (-D * w + c * inv)) % q] -= g
                for r in range(q - 1, deg - 1, -1):
                    lead = v[r]
                    if lead:
                        for i, c in lower:
                            v[r - deg + i] -= lead * c
                assert not any(v[:deg]), (q, D, a, b)
    return q**3


def valuation_cap(D, p, m):
    """min(k, v_p(D)) for m = p**k, with v_p(0) infinite."""
    h, power = 0, p
    while power <= m and D % power == 0:
        h += 1
        power *= p
    return h


@cache
def unit_counts(Q):
    """Table S_Q(0,0) from E=0 on the original variables.

    Replacing (u,v) by (a*u,a*v) and (j,l) by (j+b,l+b) reduces the count
    with arbitrary unit a to this one with a=1, b=0. Each j determines
    exactly one l when v is a unit.
    """
    result = [[0] * Q for _ in range(Q)]
    for u, _ in unit_inverses(Q):
        for v, inv in unit_inverses(Q):
            step = u * inv % Q
            ell = (u * u * inv - v) % Q
            for row in result:
                row[ell] += 1
                ell = (ell + step) % Q
    return result


def check_local(Q):
    """Section 6. CRT, zero frequency, exact first mean, and prime powers."""
    table = unit_counts(Q)
    F = phi(Q)
    factors = prime_powers(Q)
    assert sum(map(sum, table)) == Q * F * F
    for j in range(Q):
        for ell in range(Q):
            n = table[j][ell]
            assert n == prod(unit_counts(m)[j % m][ell % m] for _, m in factors)
            assert n <= 2 * Q * tau(4 * Q)
            if len(factors) != 1:
                continue
            p = factors[0][0]
            D = (j - ell) * (j + ell)
            h = valuation_cap(D, p, Q)
            if p == 2:
                assert Q * n <= 24 * (1 + h) * F**2
            else:
                base = unit_counts(p)[j % p][ell % p]
                if h == 0:
                    assert p - 5 <= base <= p - 1
                else:
                    assert base <= 2 * p
                majorant = p * base + 3 * max(0, h - 1) * (p - 1)**2
                assert n * Q * (p - 1)**2 <= majorant * F**2
    return Q * Q


def check_lift(Q):
    """Section 5. Count all pairs before imposing unit tests, modulo Q and 4Q."""
    a = 1 if Q % 2 == 0 else Q + 2
    q = 4 * Q
    assert gcd(a, q) == 1
    image = {}
    for u in range(q):
        for v in range(q):
            key = 2 * a * (u - v) % q, 2 * a * (u + v) % q
            image[key] = image.get(key, 0) + 1
    assert set(image.values()) == {8}
    for j in range(Q):
        for ell in range(Q):
            D = (j - ell) * (j + ell)
            n = sum((a * (u*u - v*v) + j*u - ell*v) % Q == 0
                    for u in range(Q) for v in range(Q))
            lifted = sum(size for (x, y), size in image.items()
                         if ((x + j - ell) * (y + j + ell) - D) % q == 0)
            assert 16 * n == lifted
            if (Q & (Q - 1)) == 0:
                assert n <= 2 * Q * (3 + valuation_cap(D, 2, Q))
    return Q * Q


def check_same_time(Q):
    """Section 7. Count residue classes solving the linear congruence."""
    cases = 0
    for a, _ in unit_inverses(Q):
        for h in range(1, Q):
            mod = Q // gcd(Q, h)
            counts = [0] * mod
            for u in range(mod):
                counts[(a * h - 2 * a * u) % mod] += 1
            assert max(counts) <= 2
            cases += 1
    return cases


def check_sieve(Q, z):
    """Section 7. Solve the triangular system and check the sieve main term."""
    indices = [i for i in range(1, z + 1) if moebius(i) and gcd(i, Q) == 1]
    G = sum(Fraction(1, phi(i)) for i in indices)
    weights = {}
    for d in reversed(indices):
        rhs = Fraction(moebius(d), phi(d)) / G
        tail = sum(v / e for e, v in weights.items() if e % d == 0)
        weights[d] = d * (rhs - tail)
    assert weights[1] == 1
    assert all(abs(v) <= d for d, v in weights.items())
    main = sum(weights[d] * weights[e] / lcm(d, e) for d in indices for e in indices)
    assert main == 1 / G
    harmonic = sum(Fraction(1, h) for h in range(1, z + 1))
    restricted = sum(Fraction(1, h) for h in range(1, z + 1) if gcd(h, Q) == 1)
    assert G >= restricted >= Fraction(phi(Q), Q) * harmonic
    return 1


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so that all assertions are enabled.")
    moduli = [*range(1, 33), 36, 40, 45, 48, 54, 60, 64]
    print("Hyperbola identity (moduli, triples)", len(moduli), sum(map(check_hyperbola, moduli)))
    moduli = [*range(2, 25), 27, 32, 36]
    print("Lift to 4Q (moduli, time pairs)", len(moduli), sum(map(check_lift, moduli)))
    moduli = [*range(2, 65), 72, 81, 96, 100, 108, 121, 125, 128, 144, 169, 200, 216, 225, 243, 256]
    print("Local counts (moduli, time pairs)", len(moduli), sum(map(check_local, moduli)))
    print("Same-time congruence (triples)", sum(map(check_same_time, range(2, 97))))
    levels = [1, 2, 3, 5, 9, 16, 24, 32, 49, 60]
    print("Sieve (modulus, level) pairs", sum(check_sieve(Q, z) for Q in range(2, 81) for z in levels))
    print("All finite exact checks passed.")


if __name__ == "__main__":
    main()
