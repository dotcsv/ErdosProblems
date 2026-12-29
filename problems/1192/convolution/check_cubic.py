"""Finite checks for the cubic example, independent of the series calculation.
Use Python 3.9 or later. No third-party libraries or external files.
"""
from collections import defaultdict
from math import factorial
from itertools import product


def check(p):
    # The caller supplies primes 1 mod 3.
    roots = [x for x in range(p) if pow(x, 3, p) == 1]
    assert len(roots) == 3
    h = (p - 1) // 3
    limit = p + 8
    invfact = [pow(factorial(i), -1, p) for i in range(p)]
    poly = {(0, 0, 0): 1}
    for index, a in enumerate(roots):
        dmax = limit - (2 - index) * (h + 1)
        # Homogeneous terms of 1_{a C} vanish below h by power sums.
        cutoff = limit - 2 * (h + 1)
        fac = defaultdict(int)
        for i, j in product(range(cutoff), repeat=2):
            for k in range(cutoff - i - j):
                w = i + 2 * j + 3 * k
                if not w or w % (p - 1):
                    continue
                co = -pow(a, i + j + k, p) * invfact[i] * invfact[j] * invfact[k]
                # Apply the full (exp Z_3 - 1), including higher terms.
                for t in range(1, cutoff - i - j - k + 1):
                    fac[i, j, k + t] += co * invfact[t]
        out = defaultdict(int)
        for (i, j, k), u in poly.items():
            for (b, c, d), v in fac.items():
                key = (i+b, j+c, k+d)
                if max(key) < p and sum(key) <= dmax:
                    out[key] += u * v
        poly = {t: v % p for t, v in out.items() if v % p}
    key = (0, 18, p-10)
    assert min(map(sum, poly)) == p + 8
    assert poly[key] == -pow(255091680 * factorial(h)**3, -1, p) % p
    print(f"p={p:3}  order={min(map(sum, poly)):3}  terms={len(poly)}  coeff{key}={poly[key]}")


if __name__ == "__main__":
    for prime in (43, 61, 73, 97, 103, 109, 127, 163, 193):
        check(prime)


def offsets(p, max_j):
    # Compute the polynomial in W=XZ/Y² at each offset from h in a single factor.
    # This route keeps the middle coefficient Y rather than translating t.
    h = (p-1) // 3
    assert 18 * max_j < p-1
    bases = [a for a in range(p) if pow(a, 3, p) == 1]
    assert len(bases) == 3
    n_max = 6 * max_j
    out = {(0, 0): 1}
    for a in bases:
        fac = {}
        for n in range(n_max+1):
            for i in range(3*n//2+1):
                j = 3*n-2*i
                k = h+n-i-j
                if k < 0:
                    continue
                fac[n,i] = pow(a,n,p) * factorial(h) * pow(
                    factorial(i)*factorial(j)*factorial(k), -1, p) % p
        res = defaultdict(int)
        for (n, i), u in out.items():
            for (m, l), v in fac.items():
                if n+m <= n_max:
                    res[n+m, i+l] += u*v
        out = {k:v%p for k,v in res.items() if v%p}
    assert all(n % 6 == 0 for n, i in out)
    assert all((6*j, 0) in out for j in range(max_j+1))
    for m in range(1, 4*max_j+1):
        survives = [p-1+3*m+n for n,i in out if 0 <= p-1+3*m-2*n+i < p]
        assert min(survives) == p-1+3*m+6*((m+3)//4)
    print(f"p={p:3}  shifts=1..{4*max_j}  nonzero offsets={sorted(set(n for n, i in out))}")


if __name__ == "__main__":
    for prime in (193, 229, 241, 349, 433, 571, 757, 991):
        offsets(prime, 6)
