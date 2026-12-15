"""usage: enum_one.py n w s out.jsonl [extra]  -- SAT-enumerate sort(n,w) circuits of size s (blocking ordered gate-function tuples), append JSON lines.
Wrap in `timeout 120`; last line of stdout says EXHAUSTED or not."""
import sys, json, time
sys.path.insert(0, '../experiments')
import satenum
n, w, s, out = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
extra = int(sys.argv[5]) if len(sys.argv) > 5 else 0
f = open(out, 'w'); c = 0
for ck in satenum.enumerate_circuits('sort', n, w, s, mode='func', maxn=10**7, tlimit=100, extra=extra):
    if ck is None:
        print('EXHAUSTED', c, flush=True); break
    f.write(json.dumps(ck) + '\n'); f.flush(); c += 1
else:
    print('CAPPED', c, flush=True)
