#!/usr/bin/env python3
"""Offline, dependency-free checks for the upper bound in Section 3 of the article centerpole-free-group.tex. Uppercase means inverse."""
from collections import deque

INV = dict(zip("abAB", "ABab"))
C = ("", "a", "b", "ab")
R = "abAB"
T = "bABa"
# Labels are applied from left to right; "" is the centre 1.
LEFT_R = ("b", "", "a", "ab")
RIGHT_T = ("a", "ab", "a", "", "b", "a")


def mul(*words):
    out = []
    for word in words:
        for letter in word:
            if out and out[-1] == INV[letter]:
                out.pop()
            else:
                out.append(letter)
    return "".join(out)


def inverse(word):
    return "".join(INV[x] for x in reversed(word))


def reflect(c, word):
    return mul(c, inverse(word), c)


def apply(labels, word):
    for c in labels:
        word = reflect(c, word)
    return word


def ball(radius):
    level = [""]
    yield ""
    for _ in range(radius):
        level = [w + c for w in level for c in "abAB"
                 if not w or w[-1] != INV[c]]
        yield from level


def check_cycle(vertices, labels):
    assert len(vertices) == len(labels) + 1
    assert len(labels) >= 3 and len(labels) % 2 == 1
    assert vertices[0] == vertices[-1]
    assert len(set(vertices[:-1])) == len(labels)
    for x, y, c in zip(vertices, vertices[1:], labels):
        assert c in C and x != y and reflect(c, x) == y


def find_odd_cycle(centres, root=R, depth_limit=9):
    distances, parents = {root: 0}, {root: None}
    queue = deque([root])

    def path(x):
        vertices, labels = [x], []
        while parents[x] is not None:
            x, c = parents[x]
            vertices.append(x)
            labels.append(c)
        return vertices[::-1], labels[::-1]

    while queue:
        x = queue.popleft()
        if distances[x] >= depth_limit:
            continue
        for c in centres:
            y = reflect(c, x)
            if y == x:  # Exclude singleton loops: they prove nothing here.
                continue
            if y not in distances:
                distances[y] = distances[x] + 1
                parents[y] = (x, c)
                queue.append(y)
            elif distances[x] % 2 == distances[y] % 2:
                vx, lx = path(x)
                vy, ly = path(y)
                i = 0
                while i < min(len(vx), len(vy)) and vx[i] == vy[i]:
                    i += 1
                return (vx[i-1:] + vy[i-1:][::-1],
                        lx[i-1:] + [c] + ly[i-1:][::-1], len(distances))
    return None, None, len(distances)


def odd_cycle_from_walk(vertices, labels):
    # Keep a simple path; an odd return closes a simple odd cycle.
    stack_v, stack_c, positions = [vertices[0]], [], {vertices[0]: 0}
    for c, y in zip(labels, vertices[1:]):
        if y not in positions:
            stack_c.append(c)
            positions[y] = len(stack_v)
            stack_v.append(y)
            continue
        j = positions[y]
        if (len(stack_v) - j) % 2:
            return stack_v[j:] + [y], stack_c[j:] + [c]
        for v in stack_v[j+1:]:
            del positions[v]
        stack_v = stack_v[:j+1]
        stack_c = stack_c[:j]
    raise AssertionError("Odd closed walk must contain an odd simple cycle")


def walk(n):
    labels = (RIGHT_T * n + LEFT_R[::-1] * (2*n)
              + RIGHT_T[::-1] * n + ("",))
    vertices = [R * n]
    for c in labels:
        vertices.append(reflect(c, vertices[-1]))
    assert len(labels) == 20*n + 1
    assert vertices[-1] == vertices[0]
    assert all(x != y for x, y in zip(vertices, vertices[1:]))
    assert all(4*n - 12 <= len(x) <= 8*n + 12 for x in vertices)
    assert vertices[6*n] == mul(R*n, T*n)
    assert vertices[14*n] == mul(inverse(R)*n, T*n)
    assert vertices[20*n] == inverse(R)*n
    return vertices, labels


def main():
    words = list(ball(6))
    for word in words:
        assert apply(LEFT_R, word) == mul(R, word)
        assert apply(LEFT_R[::-1], word) == mul(inverse(R), word)
        assert apply(RIGHT_T, word) == mul(word, T)
        assert apply(RIGHT_T[::-1], word) == mul(word, inverse(T))
    print(f"PASS: four macro identities on all {len(words)} words of length <= 6")

    # Check the 17/13 centre counts and the two general commutator passages.
    x_set = ("", "a", "A", "b", "B")
    x_squared = {mul(x, y) for x in x_set for y in x_set}
    d_set = x_squared - {"aa", "AA", "bb", "BB"}
    assert len(x_squared) == 17 and len(d_set) == 13
    source_cases = 0
    for x in x_set:
        for y in x_set:
            u = mul(x, y, inverse(x), inverse(y))
            if not u:
                continue
            xy = mul(x, y)
            assert {x, y, xy} <= d_set
            # T_xy T_x^-1 T_y^-1 and T_y^-1 T_x^-1 T_xy.
            left = (y, "", x, "", "", xy)
            right = ("", xy, x, "", y, "")
            for word in words:
                assert apply(left, word) == mul(u, word)
                assert apply(right, word) == mul(word, u)
                source_cases += 1
    print(f"PASS: centre counts 17 and 13; both source passages in {source_cases} cases")

    for i in range(-12, 13):
        ri = R*i if i >= 0 else inverse(R)*(-i)
        for j in range(13):
            expected = 4*abs(i) + 4*j - (2 if i > 0 and j > 0 else 0)
            assert len(mul(ri, T*j)) == expected
    print("PASS: reduced-length formula for -12 <= i <= 12 and 0 <= j <= 12")

    for centres in [C, ("", "a", "b", "bA"),
                    ("", "a", "b", "aB"), ("", "a", "b", "aa")]:
        vertices, labels, explored = find_odd_cycle(centres)
        if vertices is None:
            print(f"BFS {centres}: no odd cycle detected; {explored} vertices discovered")
        else:
            assert len(set(vertices[:-1])) == len(labels)
            assert len(labels) % 2 == 1
            assert vertices[0] == vertices[-1]
            assert all(x != y and reflect(c, x) == y
                       for x, y, c in zip(vertices, vertices[1:], labels))
            print(f"BFS {centres}: {len(labels)}-cycle; {explored} vertices discovered")
            if centres == C:
                check_cycle(vertices, labels)
                print("  vertices:", [x or "1" for x in vertices])
                print("  centres: ", [c or "1" for c in labels])

    previous_vertices, previous_edges = set(), set()
    for n in (10, 30, 90, 270):
        vertices, labels = walk(n)
        vertex_set = set(vertices)
        edges = {tuple(sorted((x, y))) for x, y in zip(vertices, vertices[1:])}
        assert previous_vertices.isdisjoint(vertex_set)
        assert previous_edges.isdisjoint(edges)
        previous_vertices.update(vertex_set)
        previous_edges.update(edges)
        cv, cl = odd_cycle_from_walk(vertices, labels)
        check_cycle(cv, cl)
        print(f"PASS n={n}: walk={len(labels)} edges; "
              f"lengths={min(map(len, vertices))}..{max(map(len, vertices))}; "
              f"extracted simple odd cycle={len(cl)} edges; disjoint from earlier walks")
    print("All finite checks passed. The infinite family is proved in Section 3 of the article centerpole-free-group.tex.")


if __name__ == "__main__":
    main()
