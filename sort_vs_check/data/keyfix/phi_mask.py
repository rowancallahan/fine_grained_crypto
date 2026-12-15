"""(b) XOR-masking test.  Replace wire g by u=(g xor m) xor m (m = a free input bit, or an AND of two input bits) for a chosen set of wires.
Reports N, Phi, max/min drop before and after.  Expected: linear masks by inputs on NON-output wires leave Phi, drops unchanged;
masking an OUTPUT wire g adds the wire g xor m (a new non-output class, +1 rank) so Phi can grow by +1 per masked output: Phi is not
literally invariant, it is monotone (never decreases) and Phi<=N still holds."""
import sys, random
from phi import *
from adv_phi import Ev, compact

def mask_circuit(ev, gates, targets, kind, rng):
    V = ev.V; new = []; mp = {i: i for i in range(V)}   # old wire -> wire to use by consumers
    for t, (op, a, b) in enumerate(gates):
        o = V + t
        a2 = mp[a] if a >= 0 else -1; b2 = mp[b] if b >= 0 else -1
        new.append((op, a2, b2)); cur = V + len(new) - 1; mp[o] = cur
        if o in targets:
            if kind == 'in': m = rng.randrange(V)
            else:
                x, y = rng.sample(range(V), 2)
                new.append(((0, 0, 0, 1), x, y)); m = V + len(new) - 1
            new.append(((0, 1, 1, 0), cur, m)); h = V + len(new) - 1
            new.append(((0, 1, 1, 0), h, m)); mp[o] = V + len(new) - 1
    # consumers were rewired already (mp), outputs found by class
    return new

def report(ev, gates, tag):
    wires = ev.tables(gates); L = ev.live(gates, wires)
    sc = ev.score(gates, full=True)
    return f"{tag:34s} N={sc[2]:4d} Phi={sc[3]:3d} maxdrop={sc[0]:3d} mindrop={min(sc[4]):3d}"

if __name__ == '__main__':
    rng = random.Random(1)
    for fn in sys.argv[1:]:
        c = load(fn); ev = Ev(c['n'], c['w']); V = ev.V
        g = compact(ev, c['gates']); print(fn)
        print(' ', report(ev, g, 'plain'))
        wires = ev.tables(g)
        outw = {i for i, t in enumerate(wires) if min(t, t ^ ev.FULL) in ev.Fcs}
        allg = {V + t for t in range(len(g))}
        for kind in ('in', 'and'):
            print(' ', report(ev, mask_circuit(ev, g, allg - outw, kind, rng), f'mask non-outputs ({kind})'))
            print(' ', report(ev, mask_circuit(ev, g, allg, kind, rng), f'mask all incl outputs ({kind})'))
