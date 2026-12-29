"""Finite Fourier checks for quadratic agreement (Python 3.9+).

Run with python3 -B fourier.py. No external packages or data files are needed.
The tests use floating point arithmetic for complex characters. They exercise
the identities used in (F), (G) and (H), not the asymptotic error in (F).
"""

from cmath import exp
from functools import cache
from itertools import combinations_with_replacement
from math import gcd, isqrt, log, pi, prod, sin, sqrt


@cache
def roots(q):
    return [exp(2j * pi * k / q) for k in range(q)]


def dot(a, b):
    """Bilinear pairing without conjugation."""
    return sum(x * y for x, y in zip(a, b))


def masked_product(primes, seed):
    """Evaluate the masked, centered product directly and take its 2D DFT."""
    d = prod(set(primes))
    n = 1 - 17 * seed
    times = [1 + (k * k + 5 * k + 3) * seed for k in range(len(primes))]
    U = []
    for m in range(d):
        if gcd(m, d) != 1:
            U.append([0] * d)
            continue
        row = []
        for x in range(d):
            value = prod(((n + x + j * m) % q == 0) - 1/q
                         for q, j in zip(primes, times))
            row.append(value)
        U.append(row)
    e = roots(d)
    waves = [[e[(-a * m) % d] for m in range(d)] for a in range(d)]
    partial = [[dot(row, wave) for wave in waves] for row in U]
    by_x = list(zip(*partial))
    coeff = [[dot(wave, col) / d**2 for col in by_x] for wave in waves]
    for b in range(d):
        mass = sum(abs(coeff[a][b]) for a in range(d))
        assert mass <= 2**len(primes) / d + 1e-10, (primes, seed, b)
    return U, coeff


def check_second_transform(Q, d):
    """Check injectivity, the gcd identity and geometric bounds in (H)."""
    seen = set()
    weighted = 0.0
    for b in range(d):
        for ell in range(1, Q):
            u = (b * Q - ell * d) % (d * Q)
            assert u != 0 and u not in seen and gcd(u, Q) == gcd(ell, Q)
            seen.add(u)
            r = min(u, d * Q - u)
            # Absolute value of a geometric sum of Q terms.
            magnitude = sin(pi * (r % d) / d) / sin(pi * r / (d * Q))
            assert magnitude <= d * Q / r + 1e-8
            weighted += sqrt(gcd(Q, ell)) * magnitude
    divisor_sum = sum(1 / sqrt(g) for g in range(1, Q + 1) if Q % g == 0)
    assert weighted / d <= 2 * Q * (1 + log(2 * d * Q)) * divisor_sum + 1e-8
    return 1


def graph(Q, a, b, c):
    """Positive-frequency complete sums on the graph of the quadratic."""
    x = [(a * z * z + b * z + c - 1) % Q + 1 for z in range(Q)]
    e = roots(Q)
    z_waves = [[e[(h * z) % Q] for z in range(Q)] for h in range(Q)]
    graph_sums = []
    for ell in range(Q):
        wave = [e[(ell * r) % Q] for r in x]
        col = [dot(row, wave) for row in z_waves]
        if ell == 0:
            assert abs(col[0] - Q) <= 1e-8 and max(map(abs, col[1:])) <= 1e-8
        else:
            assert max(map(abs, col)) <= sqrt(2 * Q * gcd(ell, Q)) + 1e-8
        graph_sums.append(col)
    return x, graph_sums


def interval_transform(Q, d, values):
    """All transforms M or X in Section 4 with the stated frequency signs."""
    e, f = roots(Q), roots(d)
    negative = [[e[(-h * m) % Q] for m in values] for h in range(Q)]
    rows = []
    for a in range(d):
        wave = [f[(a * m) % d] for m in values]
        rows.append([dot(wave, row) for row in negative])
    return rows


def check_completion(Q, products):
    allowed = [ps for ps in products if gcd(prod(ps), Q) == 1 and prod(set(ps))**2 <= Q]
    assert allowed
    cases = hits = 0
    for a, b in ((1, 3), (Q - 1, -2)):
        x, graph_sums = graph(Q, a, b, 0)
        for rep in range(6):
            ps = allowed[((Q + 13 * rep + a) * 7) % len(allowed)]
            U, coeff = masked_product(ps, 19 * rep + a)
            d = len(U)
            start = 5 * Q + (3 * a + rep * 13) % Q
            length = Q if rep % 3 == 0 else 1 + (7 * a + rep**2) % Q
            values = range(start, start + length)
            M = interval_transform(Q, d, values)
            X = interval_transform(Q, d, range(1, Q + 1))
            MG = [[dot(wave, col) for col in graph_sums] for wave in M]
            completed = sum(coeff[r][s] * dot(MG[r], X[s])
                            for r in range(d) for s in range(d)) / Q**2
            direct = sum(U[m % d][x[m % Q] % d] for m in values)
            assert abs(completed - direct) <= 1e-7, (Q, a, rep, ps)
            cases += 1
            hits += any(x[m % Q] == Q for m in values)
    return cases, hits


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so that all assertions are enabled.")
    products = [ps for k in range(1, 5)
                for ps in combinations_with_replacement((2, 3, 5, 7), k)]
    for ps in products:
        for seed in (0, 461):
            masked_product(ps, seed)
    print("Fixed second frequency (products with times)", 2 * len(products))
    count = sum(check_second_transform(Q, d)
                for Q in range(4, 257) for d in range(2, isqrt(Q) + 1) if gcd(Q, d) == 1)
    print("Weighted second transform (modulus, period) pairs", count)
    moduli = [9, 16, 25, 27, 32, 36, 45, 49, 50, 54, 60, 63, 64, 72, 75, 80,
              81, 90, 96, 98, 100, 108, 121, 125]
    trials = [check_completion(Q, products) for Q in moduli]
    print("Graph completion (trials, trials containing x=Q)",
          sum(n for n, _ in trials), sum(k for _, k in trials))
    print("All finite Fourier checks passed within the stated tolerances.")


if __name__ == "__main__":
    main()
