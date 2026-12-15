#!/usr/bin/env python3
"""Ascending-size search per cell. Each solver call capped at CAP seconds.
usage: driver.py KIND n w [CAP]  -> appends to results.jsonl; prints summary."""
import sys, json, subprocess, time
kind, n, w = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
CAP = int(sys.argv[4]) if len(sys.argv) > 4 else 120
MAXSOL = 40 if n*w <= 6 else 1
s = 1 if kind == 'check' else n*w
lb = s-1; ub = None; log = []; timeouts = 0; best = None
while ub is None and timeouts < 4:
    t0 = time.time()
    try:
        r = subprocess.run(['python3','nandsat.py',kind,str(n),str(w),str(s),'1'],capture_output=True,text=True,timeout=CAP)
        d = json.loads(r.stdout.strip().splitlines()[-1])
        res = d['result']
    except subprocess.TimeoutExpired:
        res = 'TIMEOUT'; d = None
    log.append((s, res, round(time.time()-t0,1)))
    print(kind,n,w,log[-1],flush=True)
    if res == 'UNSAT':
        if timeouts == 0: lb = s
    elif res == 'SAT':
        ub = s; best = d['sols'][0]
        # collect many optimal circuits for gate-elimination stats
        if MAXSOL > 1:
            r = subprocess.run(['python3','nandsat.py',kind,str(n),str(w),str(s),str(MAXSOL)],capture_output=True,text=True,timeout=CAP*3)
            sols = json.loads(r.stdout.strip().splitlines()[-1])['sols']
        else: sols = [best]
    else: timeouts += 1
    s += 1
out = {'kind':kind,'n':n,'w':w,'lower':lb,'upper':ub,'log':log,'circuits':sols if ub else []}
open('results.jsonl','a').write(json.dumps(out)+'\n')
print('DONE',kind,n,w,'lower',lb,'upper',ub,flush=True)
