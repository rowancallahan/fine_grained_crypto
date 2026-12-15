"""Enumerate and verify first-gate cubes for unrestricted SORT(3,2)."""

from itertools import combinations, permutations, product


BITS = tuple(product(range(2), repeat=2))
OPS = ((0, 0, 0, 1), (0, 1, 1, 1), (0, 0, 1, 0), (0, 1, 0, 0), (0, 1, 1, 0))
GROUP = tuple(product(permutations(range(3)), range(2)))


def transform(cube, key_permutation, complement):
    a, b, table = cube
    a = 2 * key_permutation[a // 2] + a % 2
    b = 2 * key_permutation[b // 2] + b % 2
    offset = table[3 * complement]
    if a > b:
        a, b = b, a
        table = (table[0], table[2], table[1], table[3])
    normalized = tuple(table[2 * (x ^ complement) + (y ^ complement)] ^ offset
                       for x, y in BITS)
    return a, b, normalized


def orbits():
    universe = {(a, b, table) for a, b in combinations(range(6), 2) for table in OPS}
    remaining = universe.copy()
    while remaining:
        representative = min(remaining)
        orbit = {transform(representative, permutation, complement)
                 for permutation, complement in GROUP}
        assert orbit <= remaining
        assert all({transform(cube, permutation, complement)
                    for permutation, complement in GROUP} == orbit for cube in orbit)
        remaining -= orbit
        yield representative, orbit


def clauses(variable, cube):
    """Build unit clauses with resid_sat.py's V callback and six input wires."""
    a, b, table = cube
    return [[variable("s", 6, a, b)]] + [
        [variable("f", 6, p, q) * (1 if bit else -1)]
        for (p, q), bit in zip(BITS, table)
    ]


if __name__ == "__main__":
    partition = list(orbits())
    assert len(partition) == 12 and sum(len(orbit) for _, orbit in partition) == 75
    for (a, b, table), orbit in partition:
        print(a, b, "".join(map(str, table)), len(orbit))
