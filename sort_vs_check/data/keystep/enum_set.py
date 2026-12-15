"""usage: enum_set.py n w s out.jsonl total_seconds [extra]
SAT-enumerate sort(n,w) circuits of size s, one per distinct *set of gate function classes* (blocking clause forbids every
circuit whose gate-function set (up to complement) contains the found set's all-present property).  Each solver call is capped at 120 s
(interrupt); final line: EXHAUSTED k | CALL_TIMEOUT k | TOTAL_CAP k."""
import sys, json, time, threading
sys.path.insert(0, '../experiments')
import satenum
from pysat.solvers import Solver
n, w, s, out, total = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4], float(sys.argv[5])
extra = int(sys.argv[6]) if len(sys.argv) > 6 else 2
ctx = satenum.solve('sort', n, w, s, extra=extra)
cl = ctx['cl']; nv = max(abs(l) for c in cl for l in c)
X, W, N, R = ctx['X'], ctx['W'], ctx['N'], ctx['R']
Sol = Solver(name='cadical153', bootstrap_with=cl)
f = open(out, 'w'); k = 0; t0 = time.time(); status = None
while True:
    if time.time() - t0 > total: status = 'TOTAL_CAP'; break
    tm = threading.Timer(120, lambda: Sol.interrupt()); tm.start()
    r = Sol.solve_limited(expect_interrupt=True); tm.cancel()
    if r is None: status = 'CALL_TIMEOUT'; Sol.clear_interrupt(); break
    if r is False: status = 'EXHAUSTED'; break
    m = set(l for l in Sol.get_model() if l > 0)
    ck = satenum.decode(ctx, m)
    f.write(json.dumps(ck) + '\n'); f.flush(); k += 1
    # blocking: some found gate-function class absent
    tabs = []
    for i in range(N, W):
        tabs.append([1 if X[i, r_] in m else 0 for r_ in range(1, R)])
    # dedupe up to complement (normal form gates: row0 = 0)
    uniq = {}
    for t in tabs: uniq[tuple(t)] = 1
    ats = []
    for t in uniq:
        nv += 1; a = nv; ats.append(a)
        for i in range(N, W):
            for tt in (t, tuple(1 - x for x in t)):
                # a -> gate i != tt  (X values: gate i is normal-form so tt with row0=1 never equal after complement; harmless)
                Sol.add_clause([-a] + [(-X[i, r_ + 1] if tt[r_] else X[i, r_ + 1]) for r_ in range(R - 1)])
    Sol.add_clause(ats)
print(status, k, round(time.time() - t0), flush=True)
