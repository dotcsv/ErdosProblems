"""Finite tests for the integer-reference variance estimate and lifting step.

The logarithms only choose integer test weights. All checked equalities use
integer arithmetic. Run with Python 3.10+ without optimization.
"""
from collections import Counter
from itertools import combinations
from math import gcd, isqrt, log, prod


def test_variance():
    configurations = expansions = cross_products = 0
    for J in (2, 3, 5, 7):
        primes = tuple(p for p in (2, 3, 5, 7) if p <= J)
        R = prod(primes)
        scale = 97 * R
        w = {q: R * round(97 * log(q) / log(J)) for q in primes}
        for delta in range(-R // 2, R // 2):
            D = [q for q in primes if delta % q]
            pairs = list(combinations(D, 2))
            shared = [q for q in primes if not delta % q]
            for start, length in ((1, J), (J + 1, (J + 1) // 2), (R + J, J + 1)):
                configurations += 1
                columns = [[0] * R for _ in range(len(D) + len(pairs))]
                lhs = [0] * R
                constant = 0
                for k in range(start, start + length):
                    # c and z include their corresponding weights.
                    c = {q: w[q] // q if k % q else 0 for q in D}
                    U = sum(w[q] for q in shared if not k % q) + sum(c.values()) - scale
                    constant += U**2 + sum(c[q] * (w[q] - c[q]) for q in D)
                    for m in range(R):
                        z = {q: w[q] * int((delta + k*m) % q == 0) - c[q] for q in D}
                        lhs[m] += (sum(w[q] for q in primes if not (delta+k*m) % q) - scale)**2
                        for i,q in enumerate(D):
                            columns[i][m] += (2*U + w[q] - 2*c[q])*z[q]
                        for i,(q,r) in enumerate(pairs, len(D)):
                            columns[i][m] += 2*z[q]*z[r]
                for m in range(R):
                    # For a shared prime the identity requires m to be a unit.
                    if gcd(m,delta,R) == 1:
                        assert lhs[m] == constant + sum(col[m] for col in columns)
                        expansions += 1
                for col in columns:
                    assert sum(col) == 0
                for col,other in combinations(columns,2):
                    assert sum(a*b for a,b in zip(col,other)) == 0
                    cross_products += 1
    print("configurations, exact expansions, orthogonality checks",
          configurations, expansions, cross_products)
    assert (configurations, expansions, cross_products) == (744,84753,11628)


def smooth(m, cutoff):
    result = 1
    for divisor in range(2, cutoff):
        while m % divisor == 0:
            result *= divisor
            m //= divisor
    return result


def test_lifts():
    signs = Counter()
    for t in range(3,121):
        for p in range(isqrt(t)+1,t):
            if any(p % u == 0 for u in range(2,isqrt(p)+1)):
                continue
            M = t // p
            for v in (0,1,p-1,p,t,t*t):
                for n in (v % p, v, v % p + p*(t*t+1)):
                    u,w = n//p, v//p
                    assert p*(u-w) == n-v
                    for h in range(1,M+1):
                        i = p*(u+h)-n
                        assert 1 <= i <= t and (v+i) % p == 0
                        assert smooth(n+i,t) % (p*smooth(u+h,M)) == 0
                        signs[(n>v) - (n<v)] += 1
    print("lifts, negative differences, zero differences", sum(signs.values()), signs[-1], signs[0])
    assert (sum(signs.values()),signs[-1],signs[0]) == (65844,10974,32922)


if __name__ == "__main__":
    test_variance()
    test_lifts()
