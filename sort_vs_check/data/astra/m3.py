"""Construct an M=3 sorter by rerouting a live XOR in a stored sorter."""
import json
from pathlib import Path

source = Path(__file__).resolve().parents[1] / 'keyfix' / 'isoadv_3_3_dce.json'


def construct():
    c = json.loads(source.read_text())
    g = c["gates"]
    xor = [0, 1, 1, 0]
    assert g[0] == [xor, 0, 2] and g[6] == [xor, 2, 5]
    # Move wire 15 before wire 9 and insert one live gate.
    def reindex(j):
        return 9 if j == 15 else j + (j >= 9) + (9 <= j < 15)
    c["gates"] = [g[6], [xor, 0, 5], [xor, 10, 9]] + [
        [op, reindex(i), reindex(j)] for op, i, j in g[1:6] + g[7:]
    ]
    c["outputs"] = list(map(reindex, c["outputs"]))
    # Remove an inherited unused gate.
    c["gates"].pop(763 - 9)
    def shift(j):
        assert j != 763
        return j - (j > 763)
    c["gates"] = [[op, shift(a), shift(b)] for op, a, b in c["gates"]]
    c["outputs"] = list(map(shift, c["outputs"]))
    return c


if __name__ == "__main__":
    import sys
    sys.path.insert(0, str(source.parent))
    import kf
    c = construct()
    cols = kf.evaluate(c)
    assert kf.sort_ok(c, cols)
    print(len(c['gates']), [kf.loss(c, cols, {i:b}) for i in (0,3,6) for b in (0,1)],
          kf.loss(c, cols, {0:0, 3:0, 6:0}))
