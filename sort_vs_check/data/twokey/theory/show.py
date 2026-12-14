import sys, os, collections
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import tk, kf, analyze, func
HERE = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
circs = tk.load_json_circs(os.path.join(HERE, '..', 'experiments', 'circs_2_2_9.json'))
def desc(c):
    names = {0: 'x', 1: 'a1', 2: 'y', 3: 'b1'}
    out = []
    for gi, (op, a, b) in enumerate(c['gates']):
        out.append(f"g{4+gi}=op{''.join(map(str,op))}({names.get(a,'g%d'%a)},{names.get(b,'g%d'%b)})")
    return ' '.join(out) + ' outs=' + str(c['outputs'])
for ci, c in enumerate(circs):
    r = analyze.analyze(c)
    if r['E'] < 2:
        cols = kf.evaluate(c)
        print(ci, 'E', r['E'], {k: v for k, v in r.items() if k.startswith('t=')})
        print('  ', desc(c))
        for rho in ({0: ('c', 0)}, {2: ('c', 0)}):
            print('   dying', rho, tk.dying(c, cols, rho))
