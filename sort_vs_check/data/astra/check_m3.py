"""Independently check the unpacked sorter by scalar evaluation on all rows."""
from itertools import product
from m3 import construct


def check(c):
    assert c['n'] == c['w'] == 3
    rows = []
    for keys in product(range(8), repeat=3):
        wires = [int(b) for x in keys for b in f'{x:03b}']
        for op, a, b in c['gates']:
            assert -1 <= a < len(wires) and -1 <= b < len(wires)
            left = 0 if a == -1 else wires[a]
            right = 0 if b == -1 else wires[b]
            wires.append(op[2 * left + right])
        assert [wires[i] for i in c['outputs']] == [
            int(b) for x in sorted(keys) for b in f'{x:03b}'
        ]
        rows.append(wires)

    live = set(c['outputs'])
    for i in reversed(range(len(c['gates']))):
        if i + 9 in live:
            live.update(c['gates'][i][1:])
    assert set(range(9, len(rows[0]))) <= live

    def classes(fixed):
        selected = [r for r in rows if all(r[t] == b for t, b in fixed.items())]
        mask = (1 << len(selected)) - 1
        def canonical(col):
            bits = sum(v << k for k, v in enumerate(col))
            return min(bits, bits ^ mask)
        ids = [canonical(col) for col in zip(*selected)]
        return len(set(ids[9:]) - set(ids[:9]) - {0})

    n = classes({})
    losses = [n - classes({t:b}) for t in (0, 3, 6) for b in (0, 1)]
    restricted = classes({0:0, 3:0, 6:0})
    print(f'{len(rows)} rows sorted, all gates live, N={n}, losses={losses}, N000={restricted}')
    assert (n, losses, restricted) == (762, [3, 3, 2, 2, 2, 2], 749)


if __name__ == '__main__':
    check(construct())
