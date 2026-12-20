# Large-neighbourhood random walk over circuits with both tie-kills <= 4, probing for kills <= 3.
# usage: lns.py w r seconds seed startfile   (startfile: output of adv_tie.py containing a GATES line)
import sys, os, time, random, ast, json, signal, select
w, r, TIME, seed = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4])
random.seed(seed); STARTFILE = sys.argv[5]
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'adv_tie.py')).read()
head = src[:src.index('import os, time, select')]
def build(K):
    g = {'__name__': 'enc'}
    sys.argv = ['adv_tie.py', str(w), str(r), str(K)]
    exec(compile(head, 'adv_tie_head', 'exec'), g)
    from pysat.solvers import Solver
    g['s'] = Solver(name='cadical153', bootstrap_with=g['cl'])
    return g
G3, G4 = build(3), build(4)
n = 2 * w; N = n + r
gates = ast.literal_eval([l for l in open(STARTFILE) if l.startswith('GATES')][0][6:])
gates = [(u, v, tuple(f)) for u, v, f in gates]
def lits(G, k, gate):
    u, v, f = gate; g = n + k
    return [G['L'](g, u), G['Rr'](g, v)] + [(1 if b else -1) * G['P'].id(('f', g, kk)) for kk, b in enumerate(f)]
def decode(G, m):
    m = set(x for x in m if x > 0); out = []
    for g in range(n, N):
        u = [u for u in range(g) if G['L'](g, u) in m][0]; v = [v for v in range(g) if G['Rr'](g, v) in m][0]
        out.append((u, v, tuple(1 if G['P'].id(('f', g, k)) in m else 0 for k in range(3))))
    return out
def run_child(G, assum, block):
    rfd, wfd = os.pipe(); pid = os.fork()
    if pid == 0:
        os.close(rfd)
        s = G['s']
        if block: s.add_clause(block)
        ok = s.solve(assumptions=assum)
        os.write(wfd, json.dumps(decode(G, s.get_model()) if ok else None).encode()); os._exit(0)
    os.close(wfd)
    t0 = time.time(); data = b''
    while time.time() - t0 < 30:
        rl = select.select([rfd], [], [], 0.2)[0]
        if rl:
            while True:
                ch = os.read(rfd, 65536)
                if not ch: break
                data += ch
            os.waitpid(pid, 0); os.close(rfd); return ('done', json.loads(data))
    os.kill(pid, signal.SIGKILL); os.waitpid(pid, 0); os.close(rfd); return ('timeout', None)
t00 = time.time(); it = 0; moves = 0; stats = {'unsat3': 0, 'to': 0}
cur = gates
while time.time() - t00 < TIME:
    it += 1
    k = random.choice([3, 4, 5, 6, 7])
    freed = set(random.sample(range(r), k))
    fixed = []
    for i in range(r):
        if i not in freed: fixed += lits(G3, i, cur[i])
    st, res = run_child(G3, fixed, None)
    if st == 'done' and res is not None:
        print('FOUND K=3', [(a, b, tuple(c)) for a, b, c in res]); sys.stdout.flush(); json.dump(res, open('logs/FOUND_w%d_r%d.json' % (w, r), 'w')); break
    stats['unsat3' if st == 'done' else 'to'] += 1
    # move: another circuit with kills <= 4 differing on the freed gates
    fixed4 = []
    for i in range(r):
        if i not in freed: fixed4 += lits(G4, i, cur[i])
    block = [-x for i in freed for x in lits(G4, i, cur[i])[:2]]  # differ in some (L,R) of a freed gate
    block = [-x for i in freed for x in lits(G4, i, cur[i])]
    st, res = run_child(G4, fixed4, block)
    if st == 'done' and res is not None:
        cur = [(a, b, tuple(c)) for a, b, c in res]; moves += 1
    if it % 20 == 0:
        print('it', it, 'moves', moves, stats, 'elapsed %.0f' % (time.time() - t00)); sys.stdout.flush()
print('LNS done w=%d r=%d iterations=%d moves=%d K3_unsat_neighbourhoods=%d timeouts=%d' % (w, r, it, moves, stats['unsat3'], stats['to']))
print('FINAL', cur)
