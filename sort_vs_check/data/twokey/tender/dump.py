"""dump menus (menu_w.txt) and start circuits (ripple/prefix/ls outputs) in the C++ text format.
menu file: first line 'V M'; then per item: name, then V tokens: 'f' free, 'c0','c1', 'vU' (var U), 'nU' (neg var U)
circuit file: 'w s' then s lines 'op A B' with op = f00*8+f01*4+f10*2+f11"""
import sys, os, json, glob, re
sys.path.insert(0, '..')
import tk
def lutop(o): return o[0]*8+o[1]*4+o[2]*2+o[3]
def write_circ(path, c):
    with open(path, 'w') as f:
        f.write(f"{c['w']} {len(c['gates'])}\n")
        for op, a, b in c['gates']: f.write(f"{lutop(op)} {a} {b}\n")
for w in (3, 4, 5):
    its = tk.menu(w)
    with open(f'menu_{w}.txt', 'w') as f:
        f.write(f"{2*w} {len(its)}\n")
        for it in its:
            f.write(it['name'] + '\n')
            tok = []
            for v in range(2*w):
                s = it['rho'].get(v)
                tok.append('f' if s is None else (f'c{s[1]}' if s[0]=='c' else (('n' if s[2] else 'v') + str(s[1]))))
            f.write(' '.join(tok) + '\n')
    write_circ(f'start_ripple_{w}.txt', tk.ripple(w, 0)); write_circ(f'start_mux_{w}.txt', tk.ripple(w, 1)); write_circ(f'start_prefix_{w}.txt', tk.prefix_sorter(w))
# annealer outputs
k = 0
for p in sorted(glob.glob('../ls*.out')):
    for line in open(p):
        if line.startswith('RESULT'):
            r = json.loads(line[7:])
            if r['missing'] != 0: continue
            c = {'w': r['w'], 'gates': [((o>>3&1,o>>2&1,o>>1&1,o&1),a,b) for o,a,b in zip(r['ops'],r['A'],r['B'])]}
            write_circ(f"start_ls_{r['w']}_{os.path.basename(p)[:-4]}.txt", c)
