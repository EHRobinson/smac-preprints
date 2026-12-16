"""Deterministic finite sanity checks; standard library only, no network.

Run: python3 gap-lw-check.py > gap-lw-check.txt
Letters 1,2 denote a,b and negative integers denote inverses.
"""
from collections import Counter
import random


def reduce_word(w):
    out = []
    for c in w:
        if out and out[-1] == -c:
            out.pop()
        else:
            out.append(c)
    return tuple(out)


def inverse(w):
    return tuple(-c for c in reversed(w))


def primitive_decomposition(w):
    w = reduce_word(w)
    q = []
    while w and w[0] == -w[-1]:
        q.append(w[0])
        w = w[1:-1]
    if not w:
        return tuple(q), (), 0
    for d in range(1, len(w) + 1):
        if len(w) % d == 0 and w == w[:d] * (len(w) // d):
            return tuple(q), w[:d], len(w) // d
    raise AssertionError("unreachable")


class FoldedGraph:
    def __init__(self, generators):
        # A bouquet of subdivided generator loops, then Stallings folds.
        parent = [0]
        arcs = []

        def new_vertex():
            v = len(parent)
            parent.append(v)
            return v

        def find(v):
            while parent[v] != v:
                parent[v] = parent[parent[v]]
                v = parent[v]
            return v

        for w in generators:
            w = reduce_word(w)
            u = 0
            for i, c in enumerate(w):
                v = 0 if i == len(w) - 1 else new_vertex()
                arcs.extend(((u, c, v), (v, -c, u)))
                u = v
        while True:
            seen = {}
            changed = False
            for u, c, v in arcs:
                u, v = find(u), find(v)
                key = (u, c)
                if key in seen and find(seen[key]) != v:
                    parent[find(v)] = find(seen[key])
                    changed = True
                    break
                seen[key] = v
            if not changed:
                break
        self.base = find(0)
        self.adj = {(find(u), c): find(v) for u, c, v in arcs}
        self.vertices = {find(v) for v in range(len(parent))}
        self.edges = {(u, c, v) for (u, c), v in self.adj.items() if c > 0}
        self.rank = len(self.edges) - len(self.vertices) + 1
        for (u, c), v in self.adj.items():
            assert self.adj[v, -c] == u
        for w in generators:
            assert self.walk(w)[0] == self.base

    def walk(self, w, start=None, allowed=None):
        v = self.base if start is None else start
        chain = Counter()
        support = set()
        for c in w:
            if (v, c) not in self.adj:
                return None, chain, support
            u = self.adj[v, c]
            edge = (v, c, u) if c > 0 else (u, -c, v)
            if allowed is not None and edge not in allowed:
                return None, chain, support
            chain[edge] += 1 if c > 0 else -1
            support.add(edge)
            v = u
        return v, chain, support

    def in_derived(self, w):
        end, chain, _ = self.walk(w)
        return end == self.base and not any(chain.values())


def check_support(graph, x, n):
    q, r, k = primitive_decomposition(x)
    if not r:
        return False
    v = graph.walk(q)[0]
    assert v is not None
    current = v
    for e in range(1, k * n + 1):
        current = graph.walk(r, current)[0]
        assert current is not None
        if current == v:
            break
    else:
        raise AssertionError("no period")
    assert (k * n) % e == 0
    end, chain, support = graph.walk(r * e, v)
    assert end == v and not any(chain.values())
    vertices = {u for u, _, _ in support} | {w for _, _, w in support}
    rank = len(support) - len(vertices) + 1
    # The vertices over one fixed phase of the r-circle form a partial
    # injection. Its periodic vertices count total circular covering degree.
    transition = {}
    for u in vertices:
        w = graph.walk(r, u, support)[0]
        if w is not None:
            transition[u] = w
    assert len(set(transition.values())) == len(transition)
    degree = 0
    for u in vertices:
        seen = set()
        w = u
        while w in transition and w not in seen:
            seen.add(w)
            w = transition[w]
        if w == u and u in seen:
            degree += 1
    assert 1 <= e <= degree <= rank - 1 <= 1
    return True


def main():
    rng = random.Random(20261208)
    stats = Counter()
    # Added 9 Dec 2026: the distinct nontrivial x for which the hypothesis holds.
    distinct_x = set()

    def random_word(length):
        out = []
        for _ in range(length):
            out.append(rng.choice([c for c in (1, -1, 2, -2)
                                   if not out or c != -out[-1]]))
        return tuple(out)

    def substitute(w, gens):
        out = ()
        for c in w:
            g = gens[abs(c) - 1]
            out += g if c > 0 else inverse(g)
        return reduce_word(out)

    def commutator(u, v):
        return reduce_word(u + v + inverse(u) + inverse(v))

    # Explicit regression: subgroup is not root-closed, but H' is the
    # object being tested. Also exercise a nonempty basepoint stem.
    for q in ((), (2, 1, 2)):
        gens = [reduce_word(q + w + inverse(q)) for w in ((1, 1), (2,))]
        graph = FoldedGraph(gens)
        x = reduce_word(q + (1,) + inverse(q))
        assert graph.rank == 2
        assert graph.walk(x)[0] != graph.base
        assert graph.walk(reduce_word(x * 2))[0] == graph.base
        assert not graph.in_derived(reduce_word(x * 2))
    rose = FoldedGraph([(1,), (2,)])
    c = (1, 2, -1, -2)
    assert rose.in_derived(c * 2)
    assert check_support(rose, c, 2)  # period 1, not exponent 2

    groups = []
    while len(groups) < 240:
        q = random_word(rng.randint(0, 5))
        gens = [reduce_word(q + random_word(rng.randint(1, 12)) + inverse(q))
                for _ in range(2)]
        graph = FoldedGraph(gens)
        if graph.rank == 2:
            groups.append((gens, graph, None))
        else:
            stats['rejected_rank_below_two'] += 1
    for _ in range(60):
        q = random_word(rng.randint(0, 5))
        d = rng.randint(2, 6)
        gens = [reduce_word(q + w + inverse(q)) for w in ((1,) * d, (2,))]
        graph = FoldedGraph(gens)
        assert graph.rank == 2
        groups.append((gens, graph, reduce_word(q + (1,) + inverse(q))))

    for gens, graph, outside_root in groups:
        stats['rank_two_subgroup_samples'] += 1
        stats['samples_with_basepoint_valence_one'] += (
            sum(u == graph.base for u, _ in graph.adj) == 1)
        candidates = [random_word(rng.randint(0, 14)) for _ in range(80)]
        candidates += [substitute(random_word(rng.randint(1, 12)), gens)
                       for _ in range(20)]
        for _ in range(20):
            u = substitute(random_word(rng.randint(1, 7)), gens)
            v = substitute(random_word(rng.randint(1, 7)), gens)
            g = commutator(u, v)
            assert graph.in_derived(g)
            q, r, k = primitive_decomposition(g)
            candidates.append(reduce_word(q + r + inverse(q)))
            if g:
                stats['nontrivial_constructed_commutators'] += 1
                stats['constructed_commutators_with_proper_ambient_root'] += k > 1
        if outside_root is not None:
            candidates.append(outside_root)
        for x in candidates:
            in_derived = graph.in_derived(x)
            verified_support = False
            for n in range(1, 7):
                stats['candidate_exponent_pairs'] += 1
                power = reduce_word(x * n)
                if graph.walk(x)[0] != graph.base and graph.walk(power)[0] == graph.base:
                    stats['powers_entering_H_from_outside'] += 1
                if graph.in_derived(power):
                    stats['hypothesis_holds'] += 1
                    stats['nontrivial_hypothesis_holds'] += bool(x)
                    assert in_derived, (gens, x, n)
                    if x and not verified_support:
                        assert check_support(graph, x, n)
                        stats['support_and_total_degree_checks'] += 1
                        verified_support = True
                        distinct_x.add(x)
    stats['distinct_x_with_nontrivial_hypothesis'] = len(distinct_x)
    print('seed=20261208; exponents=1..6; standard-library Stallings folding')
    for key, value in sorted(stats.items()):
        print(f'{key}={value}')
    print('counterexamples=0; all assertions passed')


if __name__ == '__main__':
    main()
