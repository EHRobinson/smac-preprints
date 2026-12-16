#!/usr/bin/env python3
"""Offline exact checks for the proof in the article skew-walk-rank.pdf.

Requires the already-installed SymPy. No network, floating point, or servers.
Run: python3 verify_squarefree_skew.py > verification-output.txt
Finite checks supplement, and do not replace, the mathematical proof.
"""
from itertools import product
from random import Random
from collections import Counter
from math import gcd
import sympy as sp
from sympy.matrices.normalforms import smith_normal_form
from sympy.polys.domains import ZZ

RNG = Random(260903428)
COUNTS = Counter()


def rank2(M):
    rows = [sum((int(M[i, j]) & 1) << j for j in range(M.cols))
            for i in range(M.rows)]
    return bitrank(rows)


def bitrank(rows):
    pivots = {}
    for x in rows:
        while x:
            p = x.bit_length() - 1
            if p in pivots:
                x ^= pivots[p]
            else:
                pivots[p] = x
                break
    return len(pivots)


def skew(n, entries):
    S = sp.zeros(n)
    for (i, j), a in zip(((i, j) for i in range(n) for j in range(i+1, n)), entries):
        S[i, j], S[j, i] = a, -a
    return S


def walk(S):
    v = sp.ones(S.rows, 1)
    columns = []
    for _ in range(S.rows):
        columns.append(v)
        v = S*v
    return sp.Matrix.hstack(*columns)


def smith(M):
    D = smith_normal_form(M, domain=ZZ)
    return [abs(int(D[i, i])) for i in range(M.rows)]


def mod4_counts(M):
    """Unit elimination over Z/4: counts of Smith exponents 0, 1, >=2.

    This also works for singular matrices, counting zero Smith factors in >=2.
    """
    n = len(M)
    B = [[int(a) % 4 for a in row] for row in M]
    r = 0
    while r < n:
        pivot = next(((i, j) for i in range(r, n) for j in range(r, n)
                      if B[i][j] & 1), None)
        if pivot is None:
            break
        i, j = pivot
        B[r], B[i] = B[i], B[r]
        for row in B:
            row[r], row[j] = row[j], row[r]
        inv = B[r][r]  # 1 and 3 are their own inverses modulo 4.
        B[r] = [(a*inv) % 4 for a in B[r]]
        for i in range(r+1, n):
            a = B[i][r]
            if a:
                B[i] = [(x-a*y) % 4 for x, y in zip(B[i], B[r])]
        # Clear the pivot row by column operations. Since the pivot column
        # is zero below the pivot, the remaining lower-right block is unchanged.
        r += 1
    tail = B[r:]
    assert all(a % 2 == 0 for row in tail for a in row[r:])
    s = bitrank([sum(((a//2) & 1) << j for j, a in enumerate(row[r:]))
                 for row in tail])
    return r, s, n-r-s


def kernel2(M):
    """Binary nullspace basis as integer column vectors."""
    a = [[int(M[i, j]) & 1 for j in range(M.cols)] for i in range(M.rows)]
    pivots = []
    row = 0
    for col in range(M.cols):
        p = next((i for i in range(row, M.rows) if a[i][col]), None)
        if p is None:
            continue
        a[row], a[p] = a[p], a[row]
        for i in range(M.rows):
            if i != row and a[i][col]:
                a[i] = [x ^ y for x, y in zip(a[i], a[row])]
        pivots.append(col)
        row += 1
    basis = []
    for free in set(range(M.cols)) - set(pivots):
        v = [0]*M.cols
        v[free] = 1
        for i, p in enumerate(pivots):
            v[p] = a[i][free]
        basis.append(sp.Matrix(v))
    return basis


def primitive_mod4_witness(W):
    """Solve the lift equation W^T (K c + 2 z) = 0 mod 4, c != 0."""
    N = W.T
    K = sp.Matrix.hstack(*kernel2(N))
    H = N*K/2
    assert all(x.q == 1 for x in H)
    for sol in kernel2(H.row_join(N)):
        c, z = sol[:K.cols, :], sol[K.cols:, :]
        if any(c):
            u = K*c + 2*z
            assert any(int(x) % 2 for x in u)
            assert all(int(x) % 4 == 0 for x in N*u)
            return u.applyfunc(lambda x: int(x) % 4)
    raise AssertionError("No primitive mod-4 left-kernel witness")


def check_smith_criterion():
    matrices = [sp.Matrix(2, 2, a) for a in product(range(-2, 3), repeat=4)]
    matrices += [sp.Matrix(3, 3, [RNG.randrange(-5, 6) for _ in range(9)])
                 for _ in range(100)]
    matrices += [sp.Matrix([[a]]) for a in range(1, 19)]
    for M in matrices:
        if M.det() == 0:
            continue
        ds = smith(M)
        for p in (2, 3):
            q = p*p
            found = any(any(x % p for x in u) and
                        all(sum(int(M[i, j])*u[i] for i in range(M.rows)) % q == 0
                            for j in range(M.cols))
                        for u in product(range(q), repeat=M.rows))
            assert found == (ds[-1] % q == 0)
            COUNTS['smith_primitive_equivalences'] += 1
        assert mod4_counts(M.tolist()) == (
            sum(d % 2 == 1 for d in ds),
            sum(d % 4 == 2 for d in ds),
            sum(d % 4 == 0 for d in ds))
        COUNTS['mod4_elimination_vs_smith'] += 1
    print('Smith criterion and independent mod-4 elimination:', dict(COUNTS), flush=True)


def check_binary_lemmas():
    graphs = cyclic_subspaces = 0
    for n in range(1, 6):
        for edges in product((0, 1), repeat=n*(n-1)//2):
            S = skew(n, edges)
            Arows = [sum((int(S[i, j]) & 1) << j for j in range(n)) for i in range(n)]
            def mul(x):
                return sum(((a & x).bit_count() & 1) << i for i, a in enumerate(Arows))
            x = (1 << n)-1
            orbit = []
            for _ in range(2*n+1):
                orbit.append(x)
                x = mul(x)
            assert all(x.bit_count() % 2 == 0 for x in orbit[1:])
            assert bitrank(orbit[:n]) <= (n+1)//2
            for v in range(1 << n):
                orb = []
                x = v
                for _ in range(n):
                    orb.append(x)
                    x = mul(x)
                if any(x.bit_count() & 1 for x in orb):
                    continue
                assert all((x & y).bit_count() % 2 == 0 for x in orb for y in orb)
                assert bitrank(orb) <= n//2
                cyclic_subspaces += 1
            graphs += 1
    print(f'Binary moment/rank lemmas: all {graphs} labelled simple graphs of orders 1..5.', flush=True)
    print(f'Cyclic isotropy lemma: {cyclic_subspaces} qualifying vector-orbits (including zero).', flush=True)


def check_exact(S, label):
    n = S.rows
    W = walk(S)
    r = rank2(W)
    assert r <= (n+1)//2
    det = W.det()
    COUNTS[label+'_total'] += 1
    if det == 0:
        return
    COUNTS[label+'_nonsingular'] += 1
    ds = smith(W)
    assert abs(int(det)) == sp.prod(ds)
    assert all(ds[i+1] % ds[i] == 0 for i in range(n-1))
    if n <= 4:
        minor_gcd = 0
        for i in range(n):
            for j in range(n):
                minor_gcd = gcd(minor_gcd, abs(int(W.minor_submatrix(i, j).det())))
        assert abs(int(det)) // minor_gcd == ds[-1]
        COUNTS['minor_gcd_definition'] += 1
    assert r == sum(d % 2 for d in ds)
    assert mod4_counts(W.tolist()) == (
        sum(d % 2 == 1 for d in ds), sum(d % 4 == 2 for d in ds),
        sum(d % 4 == 0 for d in ds))
    WinvT = W.inv().T
    f = WinvT[:, n-1]
    cols = []
    v = f
    for _ in range(n):
        cols.append(v)
        v = S*v
    F = sp.Matrix.hstack(*cols)
    B = W.T*F
    assert all(x.q == 1 for x in B)
    assert abs(B.det()) == 1
    for i in range(n):
        for j in range(n):
            if i+j < n-1:
                assert B[i, j] == 0
            elif i+j == n-1:
                assert B[i, j] == (-1)**j
    assert F == WinvT*B
    COUNTS['dual_cyclic_basis'] += 1
    d = ds[-1]
    if d % 4:
        q = d if d % 2 else d//2
        V = 2*q*F
        assert q % 2 and all(x.q == 1 for x in V)
        assert all(int(x) % 2 == 0 for x in W.T*V)
        assert rank2(V) == n-r
        assert all(int(x) % 2 == 0 for x in V.T*V)
        assert r == (n+1)//2
        COUNTS['kernel_cyclic_when_no4'] += 1
    if r < (n+1)//2:
        assert d % 4 == 0
        u = primitive_mod4_witness(W)
        COUNTS['deficient_nonsingular_with_witness'] += 1
        if COUNTS['deficient_nonsingular_with_witness'] == 1:
            print('First deficient exact example:', flush=True)
            print(' S =', S.tolist(), flush=True)
            print(' det(W) =', det, '; Smith factors =', ds, '; rank2 =', r, flush=True)
            print(' primitive u mod 4 =', list(u), '; W^T u =', list(W.T*u), flush=True)


def check_oriented_graphs():
    for n in range(1, 5):
        for entries in product((-1, 0, 1), repeat=n*(n-1)//2):
            check_exact(skew(n, entries), 'exhaustive_oriented')
    print('Exhaustive oriented graphs, orders 1..4:', dict(COUNTS), flush=True)
    for n in range(5, 13):
        for _ in range(35):
            check_exact(skew(n, [RNG.choice((-1, 0, 1)) for _ in range(n*(n-1)//2)]),
                        'random_oriented')
    # The proof applies to arbitrary integral skew matrices as well.
    for n in range(2, 10):
        for _ in range(10):
            check_exact(skew(n, [RNG.randrange(-3, 4) for _ in range(n*(n-1)//2)]),
                        'random_integer_skew')
    print('Exact oriented and integer-skew checks:', dict(COUNTS), flush=True)


def check_large_mod4():
    cases = deficient = 0
    for n, repetitions in ((16, 40), (32, 30), (64, 15), (128, 5)):
        for _ in range(repetitions):
            S = [[0]*n for _ in range(n)]
            for i in range(n):
                for j in range(i+1, n):
                    a = RNG.choice((-1, 0, 1))
                    S[i][j], S[j][i] = a, -a
            columns = []
            v = [1]*n
            for _ in range(n):
                columns.append(v)
                v = [sum(a*b for a, b in zip(row, v)) % 4 for row in S]
            W = list(map(list, zip(*columns)))
            r, _, four = mod4_counts(W)
            assert r <= (n+1)//2
            if r < (n+1)//2:
                assert four > 0
                deficient += 1
            cases += 1
    print(f'Additional mod-4 checks: {cases} random orientations, orders 16,32,64,128;',
          f'{deficient} rank-deficient. No nonsingularity claim for this batch.', flush=True)


if __name__ == '__main__':
    print('Seed: 260903428. Exact arithmetic; no network.', flush=True)
    check_smith_criterion()
    check_binary_lemmas()
    check_oriented_graphs()
    check_large_mod4()
    print('ALL CHECKS PASSED. These finite checks are not a substitute for the proof.', flush=True)
