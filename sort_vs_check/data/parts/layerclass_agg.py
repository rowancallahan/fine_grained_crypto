import json, sys, collections, statistics
c = sys.argv[1] if len(sys.argv) > 1 else '0'
rows = json.load(open('layerclass_results_c%s.json' % c))
key = 'S' if (len(sys.argv) > 2 and sys.argv[2] == 'S') else 'type'
T = ['T', 'D', 'C', 'M', 'O']
def groupname(n):
    return n.split(':')[0]
print('families', len(rows), collections.Counter(r['w'] for r in rows))
for w in (2, 3, 4, 5):
    for j in range(w - 1):
        recs = []
        for r in rows:
            if r['w'] != w: continue
            L = r['layers'][j]
            if key == 'S' and not L['hasflag']: continue
            cnt = collections.Counter(d[key] if d[key] else d['type'] for d in L['dead']); sub = collections.Counter(d['sub'] for d in L['dead'])
            recs.append((r['name'], len(L['dead']), cnt, sub))
        if not recs: continue
        n = len(recs)
        print(f"\n== w={w} layer {j}: {n} families; kills min/max {min(x[1] for x in recs)}/{max(x[1] for x in recs)}")
        for t in T:
            vals = [x[2].get(t, 0) for x in recs]
            print(f"  {t}: min {min(vals)} max {max(vals)} mean {statistics.mean(vals):.2f} hist {dict(sorted(collections.Counter(vals).items()))}")
        cd = [x[2].get('C', 0) + x[2].get('D', 0) for x in recs]; M = [x[2].get('M', 0) for x in recs]
        print(f"  C+D: min {min(cd)} max {max(cd)};  M>=3: {sum(1 for m in M if m>=3)}/{n};  M==0: {sum(1 for m in M if m==0)}")
        subs = collections.Counter()
        for x in recs: subs.update(x[3])
        print('  subtypes total:', dict(subs))
