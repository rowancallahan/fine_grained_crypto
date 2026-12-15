"""(2) thin-lemma hypotheses on M=3 families, both c=0 (as is) and c=1 (dual circuit: op'(u,v)=not op(not u,not v); const0 wire -> const1 absorbed).
Uses h3check_impl2 (independent impl).  For each top i with kill>=3 at that c: admissible (g,t) instances, |K|=3&Masked, TwoKill, conclusion kill, N vs 8(w+2)-4.
usage: m3_hyp.py fam.json ..."""
import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import h3check_impl2 as H

def dual_json(path, out):
    c = json.load(open(path)); g2 = []
    for op, a, b in c['gates']:
        o2 = [1 - op[2 * (1 - x) + (1 - y)] for x in (0, 1) for y in (0, 1)]
        if a == -1: o2 = [o2[2 + y] if False else o2[2 * 1 + (k % 2)] for k in range(4)] if False else [o2[2 + (k % 2)] for k in range(4)]
        if b == -1: o2 = [o2[2 * (k // 2) + 1] for k in range(4)]
        g2.append([o2, a, b])
    c['gates'] = g2; json.dump(c, open(out, 'w'))

def run(path):
    rows = []
    for ver in ('c0', 'c1'):
        p = path
        if ver == 'c1':
            p = path.replace('.json', '_dual.json'); dual_json(path, p)
        F = H.Fam(p); N0, kt = H.kill_table(F)
        for i in range(F.n):
            if kt[(i, 0)] < 3: continue
            a, b = [x for x in range(F.n) if x != i]
            for (aa, bb) in ((a, b), (b, a)):
                r = H.analyse(F, i, aa, bb)
                hyp = [q for q in r if q['hyp']]
                rows.append(dict(file=os.path.basename(path), ver=ver, i=i, ab=(aa, bb), N=N0, bound=8 * F.w - 4 + 0, kill=kt[(i, 0)],
                                 adm=len(r), hyp_inst=len(hyp), isolated=sum(1 for q in hyp if not q['twokill']), concl=sorted({q['concl'] for q in r}),
                                 hyp_concl_lt5=sum(1 for q in hyp if q['concl'] < 5), kcls=sorted({q['K'] for q in r})))
        if ver == 'c1': os.remove(p)
    return rows
if __name__ == '__main__':
    for p in sys.argv[1:]:
        for r in run(p): print(json.dumps(r), flush=True)
