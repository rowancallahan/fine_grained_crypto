"""Waksman-style rearrangeable network for n wires, W(n)=W(ceil n/2)+W(floor n/2)+n-1.  Verifies by brute force that
every permutation is realised (n<=8), and tabulates per-bit costs: Waksman (4 gates/switch/bit), one-hot AND-XOR (n(2n-1)),
binary mux tree (3n(n-1)).  usage: benes.py"""
import itertools, math
def build(wires):
    """returns list of layers; each element ('sw',a,b) swaps wire labels positions a,b (positions are global slots)."""
    n = len(wires)
    if n == 1: return []
    if n == 2: return [('sw', wires[0], wires[1])]
    up = wires[:(n + 1) // 2]; lo = wires[(n + 1) // 2:]
    # input layer: pair (wires[2k], wires[2k+1]); after switch, even slot goes up, odd slot goes down.
    # We model with slots: a switch exchanges contents of two slots, then the recursive networks act on 'up' slots/'lo' slots,
    # where up = first half slots after a fixed shuffle.  Use explicit shuffle by permuting slot lists.
    pairs = [(wires[2 * k], wires[2 * k + 1]) for k in range(n // 2)]
    inp = [('sw', a, b) for a, b in pairs]
    upslots = [a for a, b in pairs] + ([wires[-1]] if n % 2 else [])
    loslots = [b for a, b in pairs]
    outp = [('sw', a, b) for a, b in pairs]
    if n % 2 == 0: outp = outp[:-1]            # Waksman: last output switch omitted
    return inp + build(upslots) + build(loslots) + outp
def count(n): return 0 if n == 1 else 1 if n == 2 else count((n + 1) // 2) + count(n // 2) + n - 1
def reach(n):
    net = build(list(range(n))); S = set()
    for st in itertools.product((0, 1), repeat=len(net)):
        a = list(range(n))
        for (_, i, j), s in zip(net, st):
            if s: a[i], a[j] = a[j], a[i]
        S.add(tuple(a))
    return len(net), len(S)
if __name__ == '__main__':
    print('n switches(formula) switches(built) perms_reached n! | gates/bit: waksman, onehot, bintree | per key')
    for n in range(2, 9):
        k, r = reach(n)
        wk, oh, bt = 4 * count(n), n * (2 * n - 1), 3 * n * (n - 1)
        print(n, count(n), k, r, math.factorial(n), '|', wk, oh, bt, '|', round(wk / n, 2), round(oh / n, 2), round(bt / n, 2), '| log2n', round(math.log2(n), 2))
    # consistent-data slice: sorting n bits by an optimal comparator network (2 gates/comparator, advice unused), 0-1 principle check
    nets = {2: [(0,1)], 3: [(0,1),(1,2),(0,1)], 4: [(0,1),(2,3),(0,2),(1,3),(1,2)],
            5: [(0,1),(3,4),(2,4),(2,3),(0,3),(0,2),(1,4),(1,3),(1,2)]}
    for n, net in nets.items():
        ok = True
        for x in itertools.product((0, 1), repeat=n):
            a = list(x)
            for i, j in net:
                if a[i] > a[j]: a[i], a[j] = a[j], a[i]
            ok &= a == sorted(a)
        print('cons slice n=%d: %d comparators = %d gates, sorts all 0/1 inputs: %s' % (n, len(net), 2 * len(net), ok))
