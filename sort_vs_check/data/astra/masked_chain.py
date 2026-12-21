"""Generate two-key sorters and check maximum exact loss per pair, widths 3–8."""

from sum_loss import check


def circuit(w):
    assert w >= 3
    gates = []

    def gate(i, j, op=6):
        gates.append([i, j, op])
        return 2*w + len(gates) - 1

    # Prefix of AstraTwentySixLoss, with the low selector supplied below.
    top = gate(0, 1, 8)
    gate(0, 1, 14)
    x = gate(1, 2)
    y = gate(3, top)
    mask = gate(x, y)

    # On the first differing pair after a tied prefix, parity is one.
    # Deeper selectors can then be arbitrary.
    parity = mask
    pairs = []
    last = 2*w - 2
    for i in range(4, last, 2):
        diff = gate(i, i+1)
        parity = gate(diff, parity)
        pairs.append((i, diff, parity))
    low = last + 1
    for i, _, parity in reversed(pairs):
        delta = gate(i+1, low)
        if i == 4:
            low = gate(low, y)
        low = gate(low, gate(parity, delta, 8))

    z = low if pairs else gate(low, y)
    u = gate(1, z)
    v = gate(u, x, 8)
    p = gate(v, gate(z, 0), 2)
    less = gate(z, gate(p, gate(u, y, 14), 2))
    for i, diff in [(2, mask)] + [(i, d) for i, d, _ in pairs]:
        swap = gate(diff, less, 4)
        gate(i, swap)
        gate(i+1, swap)

    diff = gate(last, last+1)
    swap = gate(diff, less, 8)
    gate(last, swap)
    gate(last+1, swap)
    return gates


if __name__ == '__main__':
    for width in range(3, 9):
        gates = circuit(width)
        _, losses = check(width, gates)
        assert len(gates) == 8*width - 4
        assert losses == ([6, 5, 5] if width == 3 else [6, 5] + [6]*(width-2))
        print(width, len(gates), losses)
