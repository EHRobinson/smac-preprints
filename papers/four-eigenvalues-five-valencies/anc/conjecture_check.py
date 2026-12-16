"""Check that the design with incidence matrix N (witness46.txt) is a uniform
multiplicative design that is neither normal nor reducible, in the sense of
van Dam and Spence, J. Combin. Theory Ser. A 107 (2004), Sections 1-2.

Usage:  python3 -I conjecture_check.py witness46.txt

Standard library only; exact integer and Fraction arithmetic throughout.
Rows of N are points, columns are blocks; every property is tested on N and
on its transpose.  Adapted from two separate checking scripts written in
separate sessions (a matching-closure test and a max-flow test).

Definitions used (van Dam and Spence):
  uniform multiplicative: N square, nonsingular, N N^T = s1^2 I + a a^T, a > 0;
  normal: N can be rearranged (rows and columns permuted) so that N N^T = N^T N;
  reducible: some set of t blocks has union equal to a set of t points
    (0 < t < v; t = 0 and t = v would make every uniform multiplicative design reducible).

A control run on the reducible design [F J; O Fbar] (F the Fano plane, Fbar
its complement) shows that both reducibility tests find a reducing set when
one exists.
"""
import sys, hashlib, random
from fractions import Fraction
from collections import Counter, deque
from math import isqrt


def transpose(A):
    return [list(r) for r in zip(*A)]


def gram(A):
    return [[sum(x * y for x, y in zip(r, s)) for s in A] for r in A]


def det(A):
    M = [[Fraction(x) for x in r] for r in A]
    m = len(M)
    d = Fraction(1)
    for i in range(m):
        p = next((k for k in range(i, m) if M[k][i] != 0), None)
        if p is None:
            return 0
        if p != i:
            M[i], M[p] = M[p], M[i]
            d = -d
        d *= M[i][i]
        for k in range(i + 1, m):
            f = M[k][i] / M[i][i]
            if f:
                M[k] = [x - f * y for x, y in zip(M[k], M[i])]
    return d


def rank_one_positive(G, s2):
    """Return diag(H) if H = G - s2*I equals a a^T with a > 0, else None.
    H = a a^T with a > 0 iff every entry of H is positive and
    H_ij^2 = H_ii H_jj for all i, j."""
    m = len(G)
    H = [[G[i][j] - (s2 if i == j else 0) for j in range(m)] for i in range(m)]
    if any(H[i][j] <= 0 for i in range(m) for j in range(m)):
        return None
    if any(H[i][j] ** 2 != H[i][i] * H[j][j] for i in range(m) for j in range(m)):
        return None
    return [H[i][i] for i in range(m)]


def connected(A):
    n = len(A)
    seen = {('p', 0)}
    q = deque([('p', 0)])
    while q:
        side, i = q.popleft()
        for j in range(n):
            e = A[i][j] if side == 'p' else A[j][i]
            nb = ('b' if side == 'p' else 'p', j)
            if e and nb not in seen:
                seen.add(nb)
                q.append(nb)
    return len(seen) == 2 * n


# ---- Reducibility test 1: perfect matching and closure -------------------
# N nonsingular gives a perfect matching mu (block j <-> point mu(j)), so
# |union S| >= |S| for every block set S.  Equality holds iff S is closed
# under: block j -> point p of j -> block matched to p.  A reducing set is
# therefore a nonempty proper closed set, and exists iff the closure of some
# single block is proper.
def perfect_matching(A):
    n = len(A)
    match_c = [-1] * n  # match_c[block] = point

    def aug(i, vis):
        for j in range(n):
            if A[i][j] and not vis[j]:
                vis[j] = True
                if match_c[j] == -1 or aug(match_c[j], vis):
                    match_c[j] = i
                    return True
        return False

    size = sum(1 for i in range(n) if aug(i, [False] * n))
    return size, match_c


def min_closure(A):
    n = len(A)
    size, match_c = perfect_matching(A)
    assert size == n
    block_of_point = {match_c[j]: j for j in range(n)}
    best = n
    for j0 in range(n):
        S = {j0}
        st = [j0]
        while st:
            j = st.pop()
            for p in range(n):
                if A[p][j]:
                    k = block_of_point[p]
                    if k not in S:
                        S.add(k)
                        st.append(k)
        best = min(best, len(S))
    return best


# ---- Reducibility test 2: max-flow (project selection) --------------------
# For each ordered pair (j, k), j != k, compute the maximum of |S| - |N(S)|
# over block sets S with j in S and k not in S.  A value 0 means a reducing
# set (with nonsingular N the value is never positive).
INF = 10 ** 6


def maxflow(cap, s, t):
    flow = 0
    while True:
        par = {s: None}
        q = deque([s])
        while q and t not in par:
            u = q.popleft()
            for v, c in cap[u].items():
                if c > 0 and v not in par:
                    par[v] = u
                    q.append(v)
        if t not in par:
            return flow
        b = INF * INF
        v = t
        while par[v] is not None:
            b = min(b, cap[par[v]][v])
            v = par[v]
        v = t
        while par[v] is not None:
            u = par[v]
            cap[u][v] -= b
            cap[v][u] = cap[v].get(u, 0) + b
            v = u
        flow += b


def best_deficit(A, j, k):
    n = len(A)
    s, t = 's', 't'
    cap = {s: {}, t: {}}
    for c in range(n):
        cap[('c', c)] = {}
    for r in range(n):
        cap[('r', r)] = {}
    for c in range(n):
        if c == k:
            continue
        cap[s][('c', c)] = INF if c == j else 1
        cap[('c', c)][s] = 0
        for r in range(n):
            if A[r][c]:
                cap[('c', c)][('r', r)] = INF
                cap[('r', r)][('c', c)] = 0
    for r in range(n):
        cap[('r', r)][t] = 1
        cap[t][('r', r)] = 0
    tot = sum(cap[s].values())
    return (tot - maxflow(cap, s, t)) - INF + 1


def reducing_pair_flow(A):
    n = len(A)
    for j in range(n):
        for k in range(n):
            if j != k and best_deficit(A, j, k) == 0:
                return (j, k)
    return None


def reducing_set_brute(A):
    n = len(A)
    cols = [sum(1 << r for r in range(n) if A[r][c]) for c in range(n)]
    for S in range(1, (1 << n) - 1):
        u = 0
        t = 0
        for c in range(n):
            if S >> c & 1:
                u |= cols[c]
                t += 1
        if bin(u).count('1') == t:
            return S
    return None


def report(name, N):
    n = len(N)
    T = transpose(N)
    print('==', name, ' v =', n)
    d = det(N)
    print('det N =', d, ' nonsingular:', d != 0)
    G, GT = gram(N), gram(T)
    found = None
    for s2 in range(1, n):
        a2 = rank_one_positive(G, s2)
        b2 = rank_one_positive(GT, s2)
        if a2 and b2:
            found = (s2, a2, b2)
            break
    if not found:
        print('not uniform multiplicative')
        return
    s2, a2, b2 = found
    s02 = s2 + sum(a2)
    print('N N^T = %d I + a a^T with a > 0: True; a^2 multiset' % s2, sorted(Counter(a2).items()))
    print('N^T N = %d I + b b^T with b > 0: True; b^2 multiset' % s2, sorted(Counter(b2).items()))
    print('sigma1^2 =', s2, ' sigma0^2 =', s02)
    if all(isqrt(x) ** 2 == x for x in a2):
        a = [isqrt(x) for x in a2]
        print('(N^T a)_j^2 == sigma0^2 b_j^2 for all j:',
              all(sum(N[i][j] * a[i] for i in range(n)) ** 2 == s02 * b2[j] for j in range(n)))
    print('incidence graph connected:', connected(N), ' edges:', sum(map(sum, N)))
    print('repeated points:', len(set(map(tuple, N))) < n, ' repeated blocks:', len(set(map(tuple, T))) < n)
    rep = Counter(map(sum, N))
    bsz = Counter(map(sum, T))
    print('replications (row sums):', sorted(rep.items()), ' distinct:', len(rep))
    print('block sizes (column sums):', sorted(bsz.items()), ' distinct:', len(bsz))
    print('replication multiset == block-size multiset (necessary for normal):', rep == bsz)
    print('a^2 multiset == b^2 multiset (necessary for normal):', Counter(a2) == Counter(b2))
    print('normal:', 'possible' if (rep == bsz and Counter(a2) == Counter(b2)) else False)
    print('at most two replications and two block sizes (necessary for reducible, vDS Prop. 7):',
          len(rep) <= 2 and len(bsz) <= 2)
    mc, mcT = min_closure(N), min_closure(T)
    print('closure test: smallest closed block set', mc, '/', n, ' smallest closed point set', mcT, '/', n,
          ' reducible:', mc < n or mcT < n)
    f, fT = reducing_pair_flow(N), reducing_pair_flow(T)
    print('flow test: reducing pair on blocks', f, ' on points', fT,
          ' reducible:', f is not None or fT is not None)
    if n <= 16:
        print('brute force: reducing block set', reducing_set_brute(N))


def fano_control():
    lines = [{i % 7, (i + 1) % 7, (i + 3) % 7} for i in range(7)]
    F = [[1 if p in lines[b] else 0 for b in range(7)] for p in range(7)]
    Fbar = [[1 - x for x in r] for r in F]
    return [F[i] + [1] * 7 for i in range(7)] + [[0] * 7 + Fbar[i] for i in range(7)]


def main():
    raw = open(sys.argv[1], 'rb').read()
    print('input sha256', hashlib.sha256(raw).hexdigest())
    L = raw.decode().split()
    n = int(L[0])
    rows = L[1:1 + n]
    assert len(rows) == n and all(len(r) == n and set(r) <= set('01') for r in rows)
    N = [[int(c) for c in r] for r in rows]

    random.seed(1)
    agree = red = 0
    for _ in range(300):
        m = random.randint(3, 8)
        M = [[1 if random.random() < .45 else 0 for _ in range(m)] for _ in range(m)]
        if random.random() < .5:
            t0 = random.randint(1, m - 1)
            for r in range(t0, m):
                for c in range(t0):
                    M[r][c] = 0
        if det(M) == 0:
            continue
        f = reducing_pair_flow(M) is not None
        b = reducing_set_brute(M) is not None
        c = min_closure(M) < m
        assert f == b == c, M
        agree += 1
        red += f
    print('validation: flow, closure and brute force agree on', agree,
          'random nonsingular 0/1 matrices,', red, 'of them reducible')
    report('control [F J; O Fbar], Fano plane', fano_control())
    report(sys.argv[1].split('/')[-1], N)


if __name__ == '__main__':
    main()
