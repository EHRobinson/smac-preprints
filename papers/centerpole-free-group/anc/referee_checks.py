"""Small, exhaustive free-word checks for the referee report. No dependencies.

These checks are sanity checks, not proofs of the unbounded statements.
Letters 1, 2 mean a, b; negative letters mean their inverses.
"""

from collections import Counter
from itertools import product


def reduce_word(word):
    result = []
    for letter in word:
        if result and result[-1] == -letter:
            result.pop()
        else:
            result.append(letter)
    return tuple(result)


def inverse(word):
    return tuple(-letter for letter in reversed(word))


def multiply(*words):
    return reduce_word(letter for word in words for letter in word)


def words(max_length):
    level = [()]
    result = []
    for _ in range(max_length):
        level = [w + (x,) for w in level for x in (1, -1, 2, -2)
                 if not w or w[-1] != -x]
        result.extend(level)
    return result


def substitute(word, u, v):
    images = {1: u, -1: inverse(u), 2: v, -2: inverse(v)}
    return multiply(*(images[letter] for letter in word))


def square_root(word):
    word = reduce_word(word)
    if not word:
        return ()
    prefix = []
    while len(word) > 1 and word[0] == -word[-1]:
        prefix.append(word[0])
        word = word[1:-1]
    half, remainder = divmod(len(word), 2)
    if remainder or word[:half] != word[half:]:
        return None
    return multiply(prefix, word[:half], inverse(prefix))


def symmetry(c, z):
    return multiply(c, inverse(z), c)


def display(word):
    return "".join({1: "a", -1: "A", 2: "b", -2: "B"}[x]
                   for x in word) or "1"


def main():
    # Check the root detector on known powers and nonpowers.
    for w in words(4):
        assert square_root(multiply(w, w)) == w
    assert square_root((1, 2, -1, -2)) is None

    # Noncommuting u,v freely generate a rank-two subgroup. Enumerate abstract W.
    generators = words(2)
    abstract_words = words(5)
    pairs = tested = trivial = nontrivial = squares = 0
    for u, v in product(generators, repeat=2):
        if multiply(u, v, inverse(u), inverse(v)) == ():
            continue
        pairs += 1
        for abstract_w in abstract_words:
            w = substitute(abstract_w, u, v)
            iota_w = substitute(tuple(-x for x in abstract_w), u, v)
            h = multiply(iota_w, w)
            tested += 1
            if not h:
                trivial += 1
            else:
                nontrivial += 1
                root = square_root(h)
                if root is not None:
                    squares += 1
                    print("COUNTEREXAMPLE", u, v, abstract_w, root)
    assert squares == 0
    print(f"Noncommuting ordered pairs u,v, lengths <= 2: {pairs}")
    print(f"Abstract nonempty reduced W, length <= 5: {len(abstract_words)}")
    print(f"Cases: {tested}; h=1: {trivial}; h!=1: {nontrivial}")
    print(f"Nontrivial squares among h=iota(W)W: {squares}")

    # Check the normalization identity directly, including noncommuting inputs.
    short = [()] + words(2)
    normalization_cases = 0
    for a, c, x in product(short, repeat=3):
        z = multiply(x, inverse(a))
        new_c = multiply(c, inverse(a))
        assert multiply(symmetry(c, x), inverse(a)) == symmetry(new_c, z)
        normalization_cases += 1
    print(f"Normalization identities checked: {normalization_cases}")

    # The sign colouring on the cyclic subgroup has only bounded bad endpoints.
    for centre in range(-4, 5):
        for n in range(-100, 101):
            other = 2 * centre - n
            if (n >= 0) == (other >= 0):
                assert abs(n) <= 2 * abs(centre)
    print("Cyclic sign-colouring bounds checked for centres -4,...,4.")

    # A concrete counterexample to the REPORT'S literal exponent inequality.
    # H=F(a,b), r=[a,b], C=r^2. The primitive root loop already lifts with
    # covering degree one; traversing it twice does not create degree two.
    r = (1, 2, -1, -2)
    c = multiply(r, r)
    assert all(r != r[:d] * (len(r) // d)
               for d in range(1, len(r)) if len(r) % d == 0)
    chain = {letter: c.count(letter) - c.count(-letter) for letter in (1, 2)}
    usage = Counter(abs(letter) for letter in c)
    assert chain == {1: 0, 2: 0}
    assert dict(usage) == {1: 4, 2: 4}
    print(f"Exponent warning: r={display(r)}, r^2={display(c)} in H'=F(a,b)'.")
    print(f"Zero edge-chain: {chain}; unoriented edge uses: {dict(usage)}.")
    print("Exponent d=2, but -chi(rose)=1 and elevation degree e=1.")
    print("This refutes d<=1 for arbitrary powers, not the root-closure lemma.")


if __name__ == "__main__":
    main()
