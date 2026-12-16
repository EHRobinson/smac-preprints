#!/usr/bin/env python3
"""Check that the matrix encoded in US30055.lean is the matrix in witness46.txt.

Usage: python3 -I lean_witness_match.py US30055.lean witness46.txt

US30055.lean defines `masks : List Nat` (46 numbers) and the biadjacency entry
    def nb (i j : Fin 46) : Nat := (masks.getD i 0 >>> (j : Nat)) % 2
so entry (i, j) is bit j of masks[i]. witness46.txt has the order n on its first line and then
n lines of n characters 0/1, row i giving entries (i, 0), ..., (i, n-1).

The script parses both files, checks that the definition of `nb` in the Lean file has exactly the
form above, decodes every mask, and asserts that the two 46 x 46 matrices are equal entry by entry.
Standard library only.
"""
import hashlib
import re
import sys


def sha256(path):
    with open(path, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


def lean_matrix(path):
    text = open(path, encoding="utf-8").read()
    m = re.search(r"^def masks : List \S+ := \[([0-9,\s]+)\]", text, re.M)
    assert m, "no `def masks : List Nat := [...]` line found"
    masks = [int(x) for x in m.group(1).replace("\n", " ").split(",")]
    nb = re.search(r"^def nb \(i j : Fin (\d+)\) : \S+ := \(masks\.getD i 0 >>> \(j : \S+\)\) % 2\s*$", text, re.M)
    assert nb, "the definition of `nb` is not `(masks.getD i 0 >>> (j : Nat)) % 2`"
    n = int(nb.group(1))
    assert len(masks) == n, f"{len(masks)} masks for Fin {n}"
    for i, x in enumerate(masks):
        assert 0 <= x < 2 ** n, f"mask {i} has a bit at position >= {n}"
    return n, [[(masks[i] >> j) & 1 for j in range(n)] for i in range(n)]


def witness_matrix(path):
    lines = [l.strip() for l in open(path, encoding="utf-8") if l.strip()]
    n = int(lines[0])
    rows = lines[1:]
    assert len(rows) == n, f"{len(rows)} rows, expected {n}"
    for r in rows:
        assert len(r) == n and set(r) <= {"0", "1"}, "malformed row"
    return n, [[int(c) for c in r] for r in rows]


def main():
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    lean_path, wit_path = sys.argv[1], sys.argv[2]
    print("US30055.lean sha256:", sha256(lean_path))
    print("witness46.txt sha256:", sha256(wit_path))
    nl, L = lean_matrix(lean_path)
    nw, W = witness_matrix(wit_path)
    print("order in Lean file:", nl, " order in witness file:", nw)
    assert nl == nw == 46
    diff = [(i, j) for i in range(nl) for j in range(nl) if L[i][j] != W[i][j]]
    print("entries compared:", nl * nl, " entries that differ:", len(diff))
    print("ones in Lean matrix:", sum(map(sum, L)), " ones in witness matrix:", sum(map(sum, W)))
    assert not diff, f"first differences: {diff[:5]}"
    print("PASS: the 46 bit masks of US30055.lean encode exactly the matrix N of witness46.txt.")


if __name__ == "__main__":
    main()
