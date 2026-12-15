"""Driver: python3 iso_adv_run.py n w secs [nproc]  -- sweeps (PLIT, nmask, seed), evaluates every built family with
isolation.run (SL valid + exact sorter checked there), keeps best by (max kdce, max kill) and best by (max kill, max kdce)."""
import sys, os, time, json, random, multiprocessing as mp
D = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, D)
import iso_adv, sorter as SO
CFG = [(0.9, 2), (1.0, 2), (0.6, 2), (0.9, 3), (1.0, 3)]
def work(args):
    n, w, wid, secs, slack = args
    t0 = time.time(); out = []; seed = wid * 100000; nf = 0
    while time.time() - t0 < secs:
        plit, nm = CFG[seed % len(CFG)]; SO.PLIT = plit
        s = seed; seed += 1
        try: F, outs = iso_adv.build(n, w, s, nmask=nm, slack=slack)
        except (RuntimeError, AssertionError, KeyError, IndexError): nf += 1; continue
        c = iso_adv.to_circuit(F, outs, n, w)
        try: _, _, N, rows = iso_adv.evaluate(c)
        except AssertionError: out.append(('VERIFYFAIL', s)); continue
        ks = [r['kill'] for r in rows.values()]; ds = [r['kdce'] for r in rows.values()]
        out.append((max(ks), min(ks), max(ds), min(ds), N, s, plit, nm, c))
    return out, nf
if __name__ == '__main__':
    n, w, secs = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]); npr = int(sys.argv[4]) if len(sys.argv) > 4 else 4; slack = int(sys.argv[5]) if len(sys.argv) > 5 else 0
    with mp.Pool(npr) as pool: res = pool.map(work, [(n, w, i, secs, slack) for i in range(npr)])
    allr = [r for o, _ in res for r in o if r[0] != 'VERIFYFAIL']; nf = sum(f for _, f in res)
    bad = [r for o, _ in res for r in o if r[0] == 'VERIFYFAIL']
    print(f"cell ({n},{w}) slack={slack}: built {len(allr)} failed {nf} verifyfail {len(bad)}  targets 4w-2={4*w-2} 4w+4n-10={4*w+4*n-10}")
    if allr:
        bk = min(allr, key=lambda r: (r[0], r[2])); bd = min(allr, key=lambda r: (r[2], r[0]))
        for nm, r in (('best-ordinary', bk), ('best-dce', bd)):
            print(f"  {nm}: seed={r[5]} plit={r[6]} nmask={r[7]} N={r[4]} kill max/min={r[0]}/{r[1]} kdce max/min={r[2]}/{r[3]}")
            json.dump(r[8], open(os.path.join(D, f"isoadv_{n}_{w}_{nm.split('-')[1]}" + (f"_s{slack}" if slack else "") + ".json"), 'w'))
