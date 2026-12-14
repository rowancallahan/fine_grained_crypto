"""Targeted counterexample hunts: lemma regions, 3-bit keys (adv w=3).  usage: hunt.py JOBFILE_NAME...  or  hunt.py --run NAME s B [nx ny]
Region codes (forbid letters): X,P,Q forbid those 2-variable classes; M x,y read only by AND/OR(x,y) or XOR; a/b same for x only / y only;
N/V/U no XOR gate reads (x,y)/x/y.  B=4 means 'Z(0,0) kills <= 4' (violation), B=100 feasibility (region non-empty)."""
import sys, os, json, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import adv_top, tk
REG = {  # name: (forbid, nx, ny)
 'A_dblmask_exact': ('XPQM', 3, 3), 'B_dblmask': ('XPQM', None, None), 'C_xmask_yAND': ('XPQaU', None, None),
 'G_any': ('', None, None), 'D_AND_both': ('XPQN', None, None), 'E_Pcase_dblmask': ('XQM', None, None), 'F_thin_any': ('XPQ', None, None)}
def seed_tables(w, kind):
    import kf, func
    c = {'xor': tk.ripple(w, 0), 'mux': tk.ripple(w, 1), 'prefix': tk.prefix_sorter(w)}[kind]
    cols = kf.evaluate(c); V = 2 * w
    # kf rows: variable v is bit (V-1-v) of the row index; SAT rows: variable p is bit p.  Convert.
    R = 1 << V; perm = [sum(((r >> p) & 1) << (V - 1 - p) for p in range(V)) for r in range(R)]
    tabs = []
    for i in range(len(c['gates'])):
        if not func.depends(c, cols, V + i, 0) and not func.depends(c, cols, V + i, w):
            tabs.append([int(cols[V + i][perm[r]]) for r in range(R)])
    return tabs
if __name__ == '__main__':
    name, s, B = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); w = int(sys.argv[4]) if len(sys.argv) > 4 else 3
    seed = sys.argv[5] if len(sys.argv) > 5 else None
    forbid, nx, ny = REG[name]
    items = [i for i in tk.menu(w) if i['name'] == 'Z0=0']
    t0 = time.time()
    res, c, dt = adv_top.solve(w, s, B, items, 110, forbid=list(forbid), cube={'nx': nx, 'ny': ny} if nx else None, symbrk=True, fixed=seed_tables(w, seed) if seed else None)
    out = {'lemma': name, 'w_adv': w, 'seed': seed, 's': s, 'B': B, 'result': res, 'solver_s': round(dt, 1), 'wall_s': round(time.time() - t0, 1)}
    if c:
        tc = adv_top.to_tk(c); import kf; cols = kf.evaluate(tc); assert kf.sort_ok(tc, cols)
        out['circuit'] = c; out['Z00_kills'] = tk.kills(tc, cols, {0: ('c', 0), w: ('c', 0)}); out['N'] = tk.N_of(cols, 2 * w)
    print(json.dumps(out), flush=True)
