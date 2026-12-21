# cubed SAT search, two-key 3-bit sorter. Encoding = lib.synth (+ adv2.extra for 'adv').
# usage: python3 cube2.py adv w r K | seed w r      env: LOG, BUDGET, NW, TL, RESUME, USED/DISTINCT (seed)
# adv : r-gate SORT(2,w) circuit (distinct, all used) in which BOTH top ties kill <= K classes
# seed: r-gate SORT(2,w) circuit, padding allowed (used=False, distinct=False) => covers all sizes <= r
# exact: r-gate SORT(2,w) circuit, distinct and all used (every minimal circuit has this form)
import sys, os, time, json, select, signal
sys.path.insert(0, '../crazy'); sys.path.insert(0, '../weighted')
import lib
ARGV = sys.argv[:]; mode, w, r = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
n, outs = lib.spec_sort(2, w)
extra = None
if mode == 'adv':
    K = int(sys.argv[4])
    src = open('adv2.py').read().split('t0 = time.time()')[0]
    sys.argv = ['adv2.py', str(w), str(r), str(K), '1', '1']
    g_ = {}; exec(src, g_); extra = g_['extra']
    assert g_['RS'] == [('tie0_0', {0: 0, 1: 0}, False), ('tie0_1', {0: 1, 1: 1}, False)]
class Cap(Exception): pass
def ex2(P, X, cl, n_, r_):
    if extra: extra(P, X, cl, n_, r_)
    raise Cap(P, cl)
used = mode in ('adv', 'exact')   # exact: r-gate circuit, distinct & all used (minimal circuits)
try: lib.synth(n, r, outs, extra=ex2, used=used, distinct=used)
except Cap as e: P, cl = e.args
from pysat.solvers import Solver
s = Solver(name='cadical153', bootstrap_with=cl)
OPS = ['100', '010', '110', '111', '001']          # (f10,f01,f11), the 5 nondegenerate normal ops
def assume_of(prefix):
    a = []
    for k, (u, v, o) in enumerate(prefix):
        g = n + k; a.append(P.id(('s', g, u, v)))
        if o != '*': a += [(1 if b == '1' else -1) * P.id(('f', g, kk)) for kk, b in enumerate(o)]
    return a
def decode(m):
    m = set(x for x in m if x > 0); gates = []
    for g in range(n, n + r):
        (u, v) = [(a, b) for b in range(g) for a in range(b) if P.id(('s', g, a, b)) in m][0]
        gates.append((u, v, tuple(1 if P.id(('f', g, k)) in m else 0 for k in range(3))))
    return gates
def sigma(c):  # key swap: input i <-> i^1
    u, v, o = c; u2, v2 = u ^ 1, v ^ 1
    return (v2, u2, o[1] + o[0] + o[2]) if u2 > v2 else (u2, v2, o)
first = [(u, v, o) for v in range(n) for u in range(v) for o in OPS]
first = [c for c in first if c <= sigma(c)]        # symmetry breaking on the first gate
stack = [[c] for c in first][::-1]
if os.environ.get('RESUME'): stack = [[tuple(c) for c in p] for p in json.load(open(os.environ['RESUME']))]
LOG = os.environ['LOG']; BUDGET = float(os.environ.get('BUDGET', '1e9'))
NW = int(os.environ.get('NW', '1')); TL = float(os.environ.get('TL', '30'))
logf = open(LOG, 'a'); active = {}; nunsat = nto = 0; found = None; t00 = time.time(); stop = []
signal.signal(signal.SIGTERM, lambda *a: stop.append(1))
def launch(prefix):
    rfd, wfd = os.pipe(); pid = os.fork()
    if pid == 0:
        signal.signal(signal.SIGTERM, signal.SIG_DFL); os.close(rfd)
        ok = s.solve(assumptions=assume_of(prefix))
        os.write(wfd, json.dumps({'sat': True, 'gates': decode(s.get_model())} if ok else {'sat': False}).encode()); os._exit(0)
    os.close(wfd); active[pid] = (prefix, time.time(), rfd)
def split(prefix):
    if prefix[-1][2] == '*': return [prefix[:-1] + [(prefix[-1][0], prefix[-1][1], o)] for o in OPS]
    assert len(prefix) < r
    g = n + len(prefix)
    return [prefix + [(u, v, '*')] for v in range(g) for u in range(v)]
def dump():
    json.dump([p for p in stack] + [a[0] for a in active.values()], open(LOG + '.open.json', 'w'))
tlast = time.time()
while (stack or active) and found is None and time.time() - t00 < BUDGET and not stop:
    while stack and len(active) < NW: launch(stack.pop())
    rl = select.select([a[2] for a in active.values()], [], [], 0.3)[0]
    for pid, (prefix, st, rfd) in list(active.items()):
        if rfd in rl:
            data = b''
            while True:
                ch = os.read(rfd, 65536)
                if not ch: break
                data += ch
            os.close(rfd); os.waitpid(pid, 0); del active[pid]
            res = json.loads(data)
            if res['sat']: found = res['gates']; logf.write(json.dumps({'cube': prefix, 'res': 'SAT', 'gates': found}) + '\n')
            else: nunsat += 1; logf.write(json.dumps({'cube': prefix, 'res': 'UNSAT', 't': round(time.time() - st, 2)}) + '\n')
        elif time.time() - st > TL:
            os.kill(pid, signal.SIGKILL); os.waitpid(pid, 0); os.close(rfd); del active[pid]
            nto += 1; stack.extend(reversed(split(prefix)))
    logf.flush()
    if time.time() - tlast > 120: dump(); tlast = time.time()
for pid in list(active): os.kill(pid, signal.SIGKILL); os.waitpid(pid, 0)
openp = [p for p in stack] + [a[0] for a in active.values()]
json.dump(openp, open(LOG + '.open.json', 'w'))
print('%s w=%d r=%d %s: %s unsat_cubes=%d splits=%d open_cubes=%d time=%.0fs' % (mode, w, r, ARGV[4:], 'SAT' if found else ('UNSAT' if not openp else 'INCOMPLETE'), nunsat, nto, len(openp), time.time() - t00), flush=True)
if found: print('GATES', found)
