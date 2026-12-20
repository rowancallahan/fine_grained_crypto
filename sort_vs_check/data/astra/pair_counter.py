"""Exact Boolean ANF check for the two-level PairKillOpen counterexample.
A monomial is the bit mask of its variables. The empty mask represents 1.
No truth-table sampling or circuit search.
"""
from collections import Counter
from itertools import combinations, product


def multiply(a, b):
    result = set()
    for x in a:
        for y in b:
            result.symmetric_difference_update({x | y})
    return frozenset(result)


def majority(a, b, c):
    return multiply(a, b) ^ multiply(a, c) ^ multiply(b, c)


def check(fixed):
    gates = set()

    def raw(i):
        if i in fixed:
            return frozenset({0} if fixed[i] else ())
        return frozenset({1 << i})

    def gate(poly):
        # Strip constant coefficient for complement classes only.
        key = poly - {0}
        if len(key) > 1 or any(m & (m - 1) for m in key):
            gates.add(key)
        return poly

    x = [raw(i) for i in range(5)]
    shares = []
    for i in range(5):
        z, r = raw(5+i), raw(10+i)
        shares.append((gate(gate(x[i] ^ z) ^ r), z, r))
    terms = [(0, 1)] + [(i, j, k) for i in range(2)
                         for j, k in combinations(range(2, 5), 2)]
    padded = []
    for term in terms:
        for factors in product(*(shares[i] for i in term)):
            value = factors[0]
            for factor in factors[1:]:
                value = gate(multiply(value, factor))
            padded.append(gate(value ^ raw(15+len(padded))))
    out = padded[0]
    for value in padded[1:]:
        out = gate(out ^ value)
    for i in range(len(padded)):
        out = gate(out ^ raw(15+i))
    assert out == majority(x[0], x[1], majority(*x[2:]))
    return len(gates), out


if __name__ == "__main__":
    before, _ = check({})
    counts = Counter()
    # A weight-four pure chain has exactly three essential inputs.
    # Auxiliary restrictions do not change the output, so first classify
    # all ways of fixing at most two of the five essential bits.
    for length in range(3):
        for subset in combinations(range(5), length):
            for bits in product(range(2), repeat=length):
                after, poly = check(dict(zip(subset, bits)))
                support = set().union(*({i for i in range(5) if m >> i & 1}
                                        for m in poly))
                if len(support) == 3:
                    assert length == 2 and before - after == 2
                    counts[after] += 1
    assert counts
    print("Original N", before, "three-essential residuals by N", dict(counts))
