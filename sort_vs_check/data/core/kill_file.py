"""Bottom kill under `bottomPeel` validity for a stored two-key circuit.
Format (keyfix/kf.py): inputs 0..2W-1, var = key*W + bit, bit 0 = top; gate [u, v, (f00,f01,f10,f11)], gate ids from 2W.
Substitutions: a_bot, b_bot := c, c' with c in {0,1, +-prefix literals, +- members of T};
T = closure of bottom-independent gate functions derivable (any binary op) from prefix atoms and T.
Prints N, best kill, the substitution, and the kill with constants/literals only.
usage: python3 kill_file.py file.json
"""
import sys, json
d = json.load(open(sys.argv[1])); W, n = d['w'], d['n']; assert n == 2
NI = 2 * W; PTS = 1 << NI; MASK = (1 << PTS) - 1
def bit(x, i): return (x >> i) & 1
inp = [sum(bit(x, i) << x for x in range(PTS)) for i in range(NI)]
def norm(t): return t ^ MASK if t & 1 else t
LITN = {norm(i) for i in inp}
def triv(t): t = norm(t); return t == 0 or t in LITN
def N(fs): return len({norm(f) for f in fs if not triv(f)})
BOT = [W - 1, 2 * W - 1]; PRE = [i for i in range(NI) if i not in BOT]
def apply(o, u, v):
    r = 0
    for x in range(PTS): r |= o[2 * bit(u, x) + bit(v, x)] << x
    return r
wires = list(inp); fam = []
for u, v, o in d['gates']:
    f = apply(o, wires[u], wires[v]); wires.append(f); fam.append(f)
# check sorter
def keyv(x, k): return sum(bit(x, k * W + j) << (W - 1 - j) for j in range(W))
outs = [wires[o] if isinstance(o, int) else None for o in d.get('outputs_ids', [])]
def sub_point(x, ca, cb):
    y = x & ~((1 << BOT[0]) | (1 << BOT[1]))
    return y | bit(ca, x) << BOT[0] | bit(cb, x) << BOT[1]
def compose(f, ca, cb):
    out = 0
    for x in range(PTS): out |= bit(f, sub_point(x, ca, cb)) << x
    return out
def depends_bottom(t): return any(bit(t, x) != bit(t, x ^ (1 << i)) for x in range(PTS) for i in BOT)
OPS = [[(o >> k) & 1 for k in range(4)] for o in range(16)]
def kill(fam):
    ws = set(inp[i] for i in PRE); T = []
    indep = [f for f in fam if not depends_bottom(f)]
    ch = True
    while ch:
        ch = False
        for f in indep:
            if f in T: continue
            L = list(ws)
            if any(apply(o, u, v) == f for u in L for v in L for o in OPS):
                T.append(f); ws.add(f); ch = True
    LITS = [0, MASK] + [inp[i] for i in PRE] + [inp[i] ^ MASK for i in PRE]
    cands = set(LITS) | set(T) | {t ^ MASK for t in T}
    n0 = N(fam); best = (-99, None); bestc = -99
    for ca in cands:
        for cb in cands:
            k = n0 - N([compose(f, ca, cb) for f in fam])
            if k > best[0]: best = (k, (ca, cb))
            if ca in LITS and cb in LITS: bestc = max(bestc, k)
    return n0, best, bestc, len(T)
if __name__ == '__main__':
    n0, best, bestc, nT = kill(fam)
    name = lambda c: next((nm for nm, v in [('0', 0), ('1', MASK)] + [(f'x{i}', inp[i]) for i in PRE] + [(f'~x{i}', inp[i] ^ MASK) for i in PRE] if v == c), 'T-wire')
    print(f"{sys.argv[1]}: W={W} gates={len(fam)} N={n0} |T|={nT} best kill={best[0]} via (a_bot,b_bot):=({name(best[1][0])},{name(best[1][1])}); constants/literals only: {bestc}")
