"""phi_mask: XOR-mask invariance of Phi.  For a sorter circuit, pick a set G of wires, a mask m (an input bit, or an XOR of 2-3 input bits built by extra gates),
and replace every consumer of g in G (gates and outputs) by u = (g ^ m) ^ m.  Report Phi before/after, split by whether the masked wires are non-outputs or outputs.
Expected (proved: Phi monotone in the class set; g^m lies in span(g,m)): non-output wires -> equal; output wires -> +1 each (g^m is a NEW non-output class outside the span)."""
import sys, os, json, random
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import phi_lib as P
XOR = (0, 1, 1, 0)

def mask_circ(c, G, rng, lin=3):
    V = c['n'] * c['w']; old = list(c['gates']); new = []; remap = {v: v for v in range(V)}; cnt = 0
    def add(a, b, op):
        new.append((a, b, op)); return V + len(new) - 1
    def rm(x): return x if x < 0 else remap[x]
    for gi, (a, b, op) in enumerate(old):
        w_ = V + gi
        new_w = add(rm(a), rm(b), op); remap[w_] = new_w
        if w_ in G:
            k = rng.choice(range(1, lin + 1)); ms = rng.sample(range(V), k)
            m = ms[0]
            for x in ms[1:]: m = add(m, x, XOR)
            h = add(new_w, m, XOR); u = add(h, m, XOR); remap[w_] = u
    return {'n': c['n'], 'w': c['w'], 'gates': new, 'outputs': [rm(o) for o in c['outputs']]}

def run(c, seed, frac=0.5):
    rng = random.Random(seed); V = c['n'] * c['w']; outs = set(c['outputs'])
    base = P.phi_full(c)['Phi']
    wires = list(range(V, V + len(c['gates']))); no = [x for x in wires if x not in outs]; oo = [x for x in wires if x in outs]
    G1 = set(rng.sample(no, int(frac * len(no)))); G2 = set(rng.sample(oo, max(1, len(oo) // 3)))
    r = {}
    for nm, G in (('nonout', G1), ('out', G2), ('both', G1 | G2)):
        m = mask_circ(c, G, rng); assert P.sort_ok(m), 'mask broke circuit'
        b = P.phi_full(m); r[nm] = (len(G), b['Phi'] - base, b['N'] - P.phi_full(c)['N'])
    return base, r

if __name__ == '__main__':
    import phi_run
    fl = dict(phi_run.fams(12))
    for name in ['nat_xor_2_3', 'nat_xor_3_2', 'nat_xor_3_3', 'nat_mux_3_2', 'nat_prefix_3_3', 'nat_xor_4_2', 'mach_3_3', 'mach_4_2', 'new_3_3_N50_s4', 'new_2_4_N24_s1', 'min22_0']:
        if name not in fl: continue
        c = P.norm_circ(fl[name]) if not isinstance(fl[name]['gates'][0][2], tuple) else fl[name]
        for seed in (1, 2, 3):
            base, r = run(c, seed)
            print(f'{name:16s} seed{seed} Phi={base}  dPhi / dN  nonout-masks(k={r["nonout"][0]}): {r["nonout"][1]:+d}/{r["nonout"][2]:+d}  out-masks(k={r["out"][0]}): {r["out"][1]:+d}/{r["out"][2]:+d}  both: {r["both"][1]:+d}/{r["both"][2]:+d}')
