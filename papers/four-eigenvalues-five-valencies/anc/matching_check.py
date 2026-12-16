#!/usr/bin/env python3
"""Check that every submatrix N(i|j) of the incidence matrix N has a perfect matching.

Usage: python3 -I matching_check.py witness46.txt

witness46.txt has the order n on its first line and then n lines of n characters 0/1;
rows of N are points, columns are blocks. For each of the n^2 pairs (i, j), N(i|j) is the
(n-1) x (n-1) matrix obtained from N by deleting row i and column j. The program looks for
a perfect matching of N(i|j) (a set of n-1 entries equal to 1, one in each remaining row and
each remaining column) with augmenting paths (Kuhn's algorithm), and reports how many of
the n^2 submatrices have none. A perfect matching of N(i|j) is also one of its transpose, so
the same result holds for N^T.

Why this matters (proof of Proposition 2.5): a reducing set of t blocks, 0 < t < n, makes the
n - t rows of the other points zero on those t columns; for i a reducing point and j a block
outside the reducing set, those n - t rows of N(i|j) have only n - 1 - t columns to use, so
N(i|j) has no perfect matching.

As a control, the program also runs on the reducible design [F J; O Fbar] on 14 points
(F the Fano plane, Fbar its complement), where some N(i|j) must have no perfect matching.
Standard library only.
"""
import hashlib
import sys


def read_matrix(path):
    raw = open(path, "rb").read()
    lines = [l.strip() for l in raw.decode().splitlines() if l.strip()]
    n = int(lines[0])
    rows = lines[1:]
    assert len(rows) == n, f"{len(rows)} rows, expected {n}"
    for r in rows:
        assert len(r) == n and set(r) <= {"0", "1"}, "malformed row"
    return hashlib.sha256(raw).hexdigest(), n, [[int(c) for c in r] for r in rows]


def has_perfect_matching(A, skip_row, skip_col):
    """Kuhn's augmenting-path algorithm on A with one row and one column deleted."""
    n = len(A)
    rows = [r for r in range(n) if r != skip_row]
    cols = [c for c in range(n) if c != skip_col]
    adj = {r: [c for c in cols if A[r][c]] for r in rows}
    match_col = {}  # column -> row

    def augment(r, seen):
        for c in adj[r]:
            if c in seen:
                continue
            seen.add(c)
            if c not in match_col or augment(match_col[c], seen):
                match_col[c] = r
                return True
        return False

    for r in rows:
        if not augment(r, set()):
            return False
    return len(match_col) == len(cols)


def failures(A):
    n = len(A)
    return [(i, j) for i in range(n) for j in range(n) if not has_perfect_matching(A, i, j)]


def fano_control():
    lines = [{i % 7, (i + 1) % 7, (i + 3) % 7} for i in range(7)]
    F = [[1 if p in lines[b] else 0 for b in range(7)] for p in range(7)]
    Fbar = [[1 - x for x in r] for r in F]
    return [F[i] + [1] * 7 for i in range(7)] + [[0] * 7 + Fbar[i] for i in range(7)]


def main():
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    sys.setrecursionlimit(10000)
    digest, n, N = read_matrix(sys.argv[1])
    print("input sha256:", digest)
    print("order:", n, " ones:", sum(map(sum, N)))

    C = fano_control()
    cf = failures(C)
    print("control (reducible design on 14 points): submatrices N(i|j) without a perfect matching:",
          len(cf), "of", len(C) ** 2)
    assert cf, "control failed: the reducible design should have an N(i|j) without a perfect matching"

    bad = failures(N)
    print("submatrices N(i|j) checked:", n * n, " without a perfect matching:", len(bad))
    assert not bad, f"first failures: {bad[:5]}"
    print(f"PASS: each of the {n * n} submatrices N(i|j) of order {n - 1} has a perfect matching,"
          " so the design has no reducing set.")


if __name__ == "__main__":
    main()
