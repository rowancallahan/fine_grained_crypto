"""Check SumSix and exact class losses on the twokey6 data (no dependencies)."""
from collections import defaultdict
from functools import cache
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1] / 'core/twokey6/circuits'


@cache
def tables(w):
    rows = 1 << (2*w)
    full = (1 << rows) - 1
    inputs = [full // ((1 << (1 << j)) + 1) << (1 << j) for j in range(2*w)]
    # Lexicographic comparison of the interleaved input keys, MSB first.
    lt = 0
    for a, b in reversed(list(zip(inputs[::2], inputs[1::2]))):
        lt = (~a & b) | (~(a ^ b) & lt)
    outputs = [(a & lt) | (b & ~lt) for j in range(w)
               for a, b in (inputs[2*j:2*j+2], inputs[2*j:2*j+2][::-1])]
    return full, inputs, outputs


def check(w, gates):
    full, inputs, outputs = tables(w)
    t = inputs.copy()
    for i, j, op in gates:
        assert 0 <= i < len(t) and 0 <= j < len(t) and 0 <= op < 16
        a, b = t[i], t[j]
        t.append(sum(v & full for k, v in enumerate((~a & ~b, ~a & b, a & ~b, a & b))
                     if op >> k & 1))

    def classes(mask):
        def norm(v):
            return min(v & mask, ~v & mask)
        return {norm(v) for v in t} - {norm(v) for v in inputs} - {0}

    base = classes(full)
    assert all(min(v, full ^ v) in base for v in outputs)
    assert len(base) == len(gates), 'non-normalized derivation'
    local, exact = [], []
    for a, b in zip(inputs[::2], inputs[1::2]):
        masks = (full ^ (a | b), a & b)
        local.append(max(sum(any(v & mask in (0, mask) for v in (t[i], t[j], t[i] ^ t[j]))
                             for i, j, _ in gates) for mask in masks))
        exact.append(max(len(base) - len(classes(mask)) for mask in masks))
    assert all(x <= y for x, y in zip(local, exact))
    return local, exact


if __name__ == '__main__':
    results = defaultdict(list)
    for path in sorted(ROOT.rglob('*.json')):
        data = json.loads(path.read_text())
        w = data['w']
        assert data['n'] == 2*w
        for i, gates in enumerate(data['circuits']):
            d, e = check(w, gates)
            results[w].append((sum(d), sum(e), max(d), max(e), path.name, i, d, e))
    for w, records in sorted(results.items()):
        print(w, len(records), 'minima', [min(col) for col in list(zip(*records))[:4]],
              'below 6w', sum(r[0] < 6*w for r in records), 'witness', min(records))
