"""Per-payload-bit cost given a free control code: inputs = k control bits (a code of the sorting
permutation sigma, all other codes don't-care) + n payload bits; outputs = the n payload bits
routed by sigma.  Min gates c_n (SAT, cap per call).  Upper bound on the slope of ROUTE in p
when the control wires are computed once and shared (cost of control NOT included)."""
import itertools, math, sys, json
import route
from exact import check_synth

def slice_min(n, code_name, cap=120, smax=40):
    perms = list(itertools.permutations(range(n)))      # out[i] = pay[perm[i]]
    m = len(perms)
    k = max(1, math.ceil(math.log2(m)))
    if code_name == 'binary':
        code = {pi: idx for idx, pi in enumerate(perms)}
    elif code_name == 'gray':
        code = {pi: idx ^ (idx >> 1) for idx, pi in enumerate(perms)}
    elif code_name == 'swaps':     # controls = comparator-network swap bits (3 for n=3, 5 for n=4)
        code = None
    rows, T = [], [[] for _ in range(n)]
    if code is not None:
        N = k + n
        for pi in perms:
            for pay in range(2 ** n):
                rows.append(code[pi] | (pay << k))
                for i in range(n): T[i].append((pay >> pi[i]) & 1)
    else:
        net = route.NET[n]; N = len(net) + n
        for pi in perms:
            # run the network on keys = inverse ranks to get swap bits
            ranks = [None] * n
            for i in range(n): ranks[pi[i]] = i        # record j goes to output position ranks[j]
            cur = list(range(n)); sw = 0; bits = []
            for a, b in net:
                s_ = ranks[cur[a]] > ranks[cur[b]]
                bits.append(int(s_))
                if s_: cur[a], cur[b] = cur[b], cur[a]
            assert [cur[i] for i in range(n)] == list(pi)
            c = sum(bit << q for q, bit in enumerate(bits))
            for pay in range(2 ** n):
                rows.append(c | (pay << len(net)))
                for i in range(n): T[i].append((pay >> pi[i]) & 1)
        k = len(net)
    out = {'n': n, 'code': code_name, 'k': k, 'up': []}
    for s in range(1, smax):
        r = route.synth(N, rows, T, s, cap)
        out['up'].append([s, r[0]])
        if r[0] == 'SAT':
            check_synth(N, rows, T, r[1], r[2]); out['min'] = s; break
        if r[0] != 'UNSAT':
            break
    return out

if __name__ == '__main__':
    n = int(sys.argv[1])
    for code in sys.argv[2:]:
        r = slice_min(n, code); print(json.dumps(r)); open('route_slice_results.jsonl', 'a').write(json.dumps(r) + '\n')


def slice_down(n, code_name, start, cap=120):
    """SAT downward from `start`: returns list of (s, status)."""
    global route
    import types
    res = []
    # reuse slice_min's row construction by a tiny monkeypatch of the size loop
    orig = route.synth
    s_iter = iter(range(start, 0, -1))
    def fake(N, rows, T, s, cap_):
        return orig(N, rows, T, next(s_iter), cap_)
    route.synth = fake
    try:
        r = slice_min(n, code_name, cap, smax=start + 1)   # loop var s only used for bookkeeping
    finally:
        route.synth = orig
    return r
