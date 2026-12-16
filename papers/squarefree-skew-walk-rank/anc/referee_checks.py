"""Independent offline checks; run with python3 -u referee_checks.py.

Uses Python integers and SymPy exact arithmetic, never floating point.
This is referee-created evidence, not the proof's missing verification script.
"""
from collections import Counter
from itertools import product
from math import gcd, lcm
from random import Random
import json
import time

from sympy import Matrix, ZZ
from sympy.matrices.normalforms import smith_normal_form

counts = Counter()
examples = {}
rng = Random(260903428)
started = time.monotonic()


def rank(a, p=2):
    a = [[int(x) % p for x in row] for row in a]
    if not a:
        return 0
    r = 0
    for j in range(len(a[0])):
        pivot = next((i for i in range(r, len(a)) if a[i][j]), None)
        if pivot is None:
            continue
        a[r], a[pivot] = a[pivot], a[r]
        inv = pow(a[r][j], -1, p)
        a[r] = [(x * inv) % p for x in a[r]]
        for i in range(r + 1, len(a)):
            c = a[i][j]
            a[i] = [(x - c * y) % p for x, y in zip(a[i], a[r])]
        r += 1
        if r == len(a):
            break
    return r


def det(a):
    a = [row[:] for row in a]
    n = len(a)
    if n == 0:
        return 1
    sign, previous = 1, 1
    for j in range(n - 1):
        pivot = next((i for i in range(j, n) if a[i][j]), None)
        if pivot is None:
            return 0
        if pivot != j:
            a[j], a[pivot] = a[pivot], a[j]
            sign = -sign
        v = a[j][j]
        for i in range(j + 1, n):
            for k in range(j + 1, n):
                numerator = a[i][k] * v - a[i][j] * a[j][k]
                assert numerator % previous == 0
                a[i][k] = numerator // previous
            a[i][j] = 0
        previous = v
    return sign * a[-1][-1]


def skew(n, entries):
    a = [[0] * n for _ in range(n)]
    for (i, j), value in zip(((i, j) for i in range(n) for j in range(i + 1, n)), entries):
        a[i][j], a[j][i] = value, -value
    return a


def walk(s, v=None, modulus=None):
    n = len(s)
    v = [1] * n if v is None else list(v)
    columns = []
    for _ in range(n):
        columns.append(v)
        v = [sum(x * y for x, y in zip(row, v)) for row in s]
        if modulus:
            v = [x % modulus for x in v]
    return [list(row) for row in zip(*columns)]


def mod4_smith_counts(a):
    """Unit elimination over Z/4; returns counts of factors 1, 2, 0 mod 4."""
    a = [[int(x) % 4 for x in row] for row in a]
    n, r = len(a), 0
    while r < n:
        pivot = next(((i, j) for i in range(r, n) for j in range(r, n) if a[i][j] % 2), None)
        if pivot is None:
            break
        i, j = pivot
        a[r], a[i] = a[i], a[r]
        for row in a:
            row[r], row[j] = row[j], row[r]
        inv = a[r][r]  # Odd units are their own inverses modulo 4.
        a[r] = [(x * inv) % 4 for x in a[r]]
        for i in range(r + 1, n):
            c = a[i][r]
            a[i] = [(x - c * y) % 4 for x, y in zip(a[i], a[r])]
        r += 1
    residual = [[a[i][j] // 2 for j in range(r, n)] for i in range(r, n)]
    s = rank(residual)
    return r, s, n - r - s


def deep_check(s):
    n = len(s)
    w = walk(s)
    determinant = det(w)
    if not determinant:
        return
    counts['deep_nonsingular'] += 1
    S, W = Matrix(s), Matrix(w)
    assert W.det() == determinant
    d = [abs(int(x)) for x in smith_normal_form(W, domain=ZZ).diagonal()]
    assert all(d[i + 1] % d[i] == 0 for i in range(n - 1))
    r = rank(w)
    assert r == sum(x % 2 for x in d)
    assert mod4_smith_counts(w) == (r, sum(x % 4 == 2 for x in d), sum(x % 4 == 0 for x in d))
    cofactors = [abs(det([[w[a][b] for b in range(n) if b != j] for a in range(n) if a != i])) for i in range(n) for j in range(n)]
    minor_gcd = gcd(*cofactors)
    assert abs(determinant) // minor_gcd == d[-1]
    dual = W.T.inv()
    assert lcm(*(int(x.q) for x in dual)) == d[-1]
    f = dual[:, n - 1]
    columns = [f]
    for _ in range(n - 1):
        columns.append(S * columns[-1])
    F = Matrix.hstack(*columns)
    B = W.T * F
    assert all(x.q == 1 for x in B)
    assert B.det() == 1  # The two antidiagonal signs actually cancel.
    for i in range(n):
        for j in range(n):
            assert B[i, j] == (-1) ** j * (S ** (i + j) * Matrix.ones(n, 1)).dot(f)
            if i + j < n - 1:
                assert B[i, j] == 0
            elif i + j == n - 1:
                assert B[i, j] == (-1) ** j
    assert F == dual * B
    if d[-1] % 4:
        q = d[-1] if d[-1] % 2 else d[-1] // 2
        K, V = 2 * q * dual, 2 * q * F
        assert all(x.q == 1 for x in K) and all(x.q == 1 for x in V)
        assert rank(K.tolist()) == rank(V.tolist()) == n - r
        assert all(int(x) % 2 == 0 for x in W.T * K)
        assert all(int(x) % 2 == 0 for x in W.T * V)
        assert all(int(x) % 2 == 0 for x in V.T * V)
        assert V == Matrix(walk(s, V[:, 0]))
        counts['deep_no_four'] += 1
    if r < (n + 1) // 2:
        assert d[-1] % 4 == 0
        counts['deep_deficient'] += 1
        examples.setdefault('deficient_exact', {'S': s, 'rank2': r, 'smith': d, 'det': determinant})


def binary_exhaustion():
    for n in range(1, 6):
        for entries in product((0, 1), repeat=n * (n - 1) // 2):
            a = [[x % 2 for x in row] for row in skew(n, entries)]
            w = walk(a, modulus=2)
            r = rank(w)
            assert r <= (n + 1) // 2
            u = [1] * n
            for k in range(1, 2 * n + 5):
                u = [sum(x * y for x, y in zip(row, u)) % 2 for row in a]
                assert sum(u) % 2 == 0, (n, k, a)
            counts['binary_graphs'] += 1
            for v in product((0, 1), repeat=n):
                h = walk(a, v, 2)
                cols = list(zip(*h))
                if all(sum(c) % 2 == 0 for c in cols):
                    assert all(sum(x * y for x, y in zip(c, d)) % 2 == 0 for c in cols for d in cols)
                    assert rank(h) <= n // 2
                    counts['isotropic_hypothesis_cases'] += 1
                counts['binary_start_vectors'] += 1
    print('Binary exhaustive:', dict(counts), flush=True)


def orientation_exhaustion():
    for n in range(1, 6):
        local = Counter()
        for entries in product((-1, 0, 1), repeat=n * (n - 1) // 2):
            s = skew(n, entries)
            w = walk(s)
            r = rank(w)
            assert r <= (n + 1) // 2
            determinant = det(w)
            local['total'] += 1
            if determinant:
                local['nonsingular'] += 1
                _, _, fours = mod4_smith_counts(w)
                if r < (n + 1) // 2:
                    assert fours > 0
                    local['deficient'] += 1
                    examples.setdefault('exhaustive_deficient', {'S': s, 'rank2': r, 'det': determinant})
            if n <= 4:
                deep_check(s)
        for key, value in local.items():
            counts['orientations_' + key] += value
        print('Orientations n =', n, dict(local), flush=True)


def primitive_checks():
    for n in range(1, 4):
        for _ in range(20):
            m = Matrix([[rng.randrange(-4, 5) for _ in range(n)] for _ in range(n)])
            if not m.det():
                continue
            ds = [abs(int(x)) for x in smith_normal_form(m, domain=ZZ).diagonal()]
            rows = m.T.tolist()
            for p in (2, 3):
                witnesses = [v for v in product(range(p * p), repeat=n) if any(x % p for x in v) and all(sum(x * y for x, y in zip(row, v)) % (p * p) == 0 for row in rows)]
                assert bool(witnesses) == (ds[-1] % (p * p) == 0)
                counts['primitive_equivalence_cases'] += 1
            if ds[-1] % 4:
                q = ds[-1] if ds[-1] % 2 else ds[-1] // 2
                k = 2 * q * m.T.inv()
                assert all(x.q == 1 for x in k)
                assert rank(k.tolist()) == n - rank(m.tolist())
                assert all(int(x) % 2 == 0 for x in m.T * k)
                counts['general_smith_image_cases'] += 1
    print('Primitive and general Smith checks complete', flush=True)


def random_checks():
    for family in ('oriented', 'integral', 'parity_sparse', 'even'):
        for trial in range(100):
            n = rng.randrange(2, 11)
            if family == 'oriented':
                entries = [rng.choice((-1, 0, 1)) for _ in range(n * (n - 1) // 2)]
            elif family == 'integral':
                entries = [rng.randrange(-5, 6) for _ in range(n * (n - 1) // 2)]
            elif family == 'parity_sparse':
                entries = [rng.choice((-4, -2, 0, 0, 0, 1, 2, 4)) for _ in range(n * (n - 1) // 2)]
            else:
                entries = [2 * rng.randrange(-3, 4) for _ in range(n * (n - 1) // 2)]
            deep_check(skew(n, entries))
            counts['random_exact_inputs'] += 1
        print('Random exact family complete:', family, flush=True)
    for trial in range(800):
        n = rng.randrange(6, 41)
        pool = (-1, 0, 1) if trial % 2 else (-6, -4, -2, 0, 1, 2, 4, 6)
        s = skew(n, [rng.choice(pool) for _ in range(n * (n - 1) // 2)])
        w4 = walk(s, modulus=4)
        r, _, fours = mod4_smith_counts(w4)
        assert r == rank(w4) and r <= (n + 1) // 2
        counts['large_modular_inputs'] += 1
        if rank(walk(s, modulus=1000003), 1000003) == n:
            counts['large_certified_nonsingular'] += 1
            if r < (n + 1) // 2:
                assert fours > 0
                counts['large_deficient'] += 1
    print('Large modular checks complete', flush=True)


if __name__ == '__main__':
    binary_exhaustion()
    orientation_exhaustion()
    primitive_checks()
    random_checks()
    result = {'status': 'PASS', 'counts': dict(counts), 'examples': examples, 'elapsed_seconds': round(time.monotonic() - started, 2)}
    with open('referee-results.json', 'w') as f:
        json.dump(result, f, indent=2)
        f.write('\n')
    print(json.dumps(result, indent=2), flush=True)
