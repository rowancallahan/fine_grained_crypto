"""usage: analyze_circs.py file.jsonl|file.json label  -> stats over distinct function-class sets"""
import sys, json, census
from collections import Counter
def circs(path):
    if path.endswith('.jsonl'):
        return [json.loads(l) for l in open(path)]
    return json.load(open(path))
def run(path):
    cs = circs(path); seen = {}; 
    for c in cs:
        c = census.norm(dict(c)); 
        n, w, V, S, wires = census.load(c)
        key = frozenset(census.cn(x) for x in wires[V:])
        if key in seen: continue
        A = census.analyse(c)
        ks = {kc: len(D) for kc, D in A['res'].items()}
        rows = census.row(A)
        seen[key] = dict(N=A['N'], maxkill=max(ks.values()), minkill=min(ks.values()), minunion=min(r['union'] for r in rows),
                         maxinter=max(r['inter'] for r in rows), mininter=min(r['inter'] for r in rows),
                         mind=min(min(r['d0'], r['d1']) for r in rows), rows=rows)
    L = list(seen.values())
    return len(cs), L
if __name__ == '__main__':
    tot, L = run(sys.argv[1])
    if not L: print(sys.argv[1], 'none'); sys.exit()
    print(sys.argv[1], 'circuits', tot, 'distinct class-sets', len(L), 'N', sorted(Counter(x['N'] for x in L).items()))
    print('  min over sets of maxkill', min(x['maxkill'] for x in L), ' distribution', sorted(Counter(x['maxkill'] for x in L).items()))
    print('  min over sets of minunion', min(x['minunion'] for x in L), ' min |D_kc|', min(x['mind'] for x in L),
          ' inter range', min(x['mininter'] for x in L), max(x['maxinter'] for x in L))
