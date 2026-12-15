"""Per-bit NF drop for NAND checkers (data for the checker analogue of Nand/PerBit three_deaths).
NF(S) = number of distinct non-atom functions (non-constant, non-literal) among the gate functions.
Removal of key 0: zero its bits top-down (bit j with bits < j already 0); after all w bits the
circuit is an (n-1)-key checker.  Removal of key n-1: set its bits to 1 top-down.
For each step: drop = NF(before) - NF(after), deaths = members that are non-atoms before and
become atoms, merges = drop - deaths.  Input p = i*w + j, j = 0 is the MSB (verified)."""
import json, glob, sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'machine'))

def load(f):
    d = json.load(open(f))
    if 'outputs' in d:
        return d['n'], d['w'], [g[:2] for g in d['gates']], d['outputs'][0]
    return d['n'], d['w'], [g[:2] for g in d['gates']], d['out']

def tables(n, w, gates, fixed):
    N = n * w; R = 1 << N; mask = (1 << R) - 1
    v = []
    for p in range(N):
        if p in fixed: v.append(mask if fixed[p] else 0); continue
        t = 0
        for x in range(R):
            if (x >> p) & 1: t |= 1 << x
        v.append(t)
    lits = set(v[p] for p in range(N) if p not in fixed)
    for a, b in gates: v.append(~(v[a] & v[b]) & mask)
    return v, lits, mask

def is_check(n, w, gates, out):
    v, _, mask = tables(n, w, gates, {})
    for x in range(1 << (n * w)):
        keys = [sum(((x >> (i * w + j)) & 1) << (w - 1 - j) for j in range(w)) for i in range(n)]
        ok = all(keys[i] <= keys[i + 1] for i in range(n - 1))
        assert ((v[out] >> x) & 1) == ok
    return True

def nonatoms(v, lits, mask, N):
    return [f not in (0, mask) and f not in lits for f in v[N:]]

def NF(v, lits, mask, N):
    return len({f for f in v[N:] if f not in (0, mask) and f not in lits})

def steps(n, w, gates, key, val):
    N = n * w; fixed = {}; res = []
    v, l, m = tables(n, w, gates, fixed)
    for j in range(w):
        na = nonatoms(v, l, m, N); nf = NF(v, l, m, N)
        fixed = dict(fixed); fixed[key * w + j] = val
        v2, l2, m2 = tables(n, w, gates, fixed)
        na2 = nonatoms(v2, l2, m2, N); nf2 = NF(v2, l2, m2, N)
        # deaths counted on distinct functions: classes of non-atom functions all of whose members become atoms
        cls = {}
        for g in range(len(gates)):
            if na[g]: cls.setdefault(v[N + g], []).append(g)
        deaths = sum(1 for f, gs in cls.items() if all(not na2[g] for g in gs))
        res.append(dict(bit=j, drop=nf - nf2, deaths=deaths, merges=nf - nf2 - deaths))
        v, l, m = v2, l2, m2
    return res

if __name__ == '__main__':
    out = []
    files = sorted(glob.glob('../machine/nand/circ_check_*.json') + glob.glob('../machine/nand/checker_*.json'))
    for f in files:
        n, w, gates, o = load(f)
        if n * w > 16 or n < 2: continue
        is_check(n, w, gates, o)
        rec = dict(file=os.path.basename(f), n=n, w=w, size=len(gates),
                   key0_zero=steps(n, w, gates, 0, 0), keylast_one=steps(n, w, gates, n - 1, 1))
        out.append(rec)
        print(rec['file'], n, w, rec['size'], 'key0:=0 drops', [s['drop'] for s in rec['key0_zero']], 'deaths', [s['deaths'] for s in rec['key0_zero']],
              '| key_last:=1 drops', [s['drop'] for s in rec['keylast_one']], 'deaths', [s['deaths'] for s in rec['keylast_one']], flush=True)
    json.dump(out, open('perbit_checker.json', 'w'), indent=0)
