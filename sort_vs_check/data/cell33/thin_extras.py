"""For thin (Case M) families: list the earliest classes of C_0(c) \\ (R u X): their gate, input roles.  Roles: r_t (first reader of top var t),
v_t (the other input of r_t), X (top output), lit (variable), other.  usage: python3 thin_extras.py file [c]"""
import sys, c33
c = c33.load(sys.argv[1]); cc = int(sys.argv[2]) if len(sys.argv) > 2 else 0
F = c33.Fam(c); V = F.V; T = c33.top_vars(F); L = F.layer(0, cc)
R, C, O = L['R'], L['C'], L['O']
role = {}
for t in T:
    r = c33.first_reader(F, t); g = c['gates'][F.first_gate[r] - V]
    role[r] = f'r{t}'
    for x in g[1:]:
        if x >= V and x in F.gcls: role.setdefault(F.gcls[x], f'v{t}')
for ci in O: role[ci] = 'X'
def nm(w):
    if w == -1: return '0'
    if w < V: return f'x{w}'
    ci = F.gcls.get(w); 
    return f'[{role.get(ci, "c%d" % ci)}{"*" if ci in C else ""}]' if ci is not None else f'alias(x{F.alias.get(w)})'
extras = sorted(C - R - O, key=lambda ci: F.first_gate[ci])
print(f'{sys.argv[1]} c={cc}: N={F.N} kill={L["kill"]} |R|={len(R)} |O|={len(O)} |C|={len(C)} extras(C\\(R u X))={len(extras)}  dying total={L["kill"]}')
print('  R classes:', [(role.get(ci), c["gates"][F.first_gate[ci]-V]) for ci in sorted(R)])
for ci in extras[:8]:
    w = F.first_gate[ci]; op, a, b = c['gates'][w - V]
    print(f'  class {ci:5d} gate {w-V:5d} op={op} inputs {nm(a)} {nm(b)}   dep={sorted(F.dep[ci])}  consumer_of_R={any(F.gcls.get(x) in R for x in (a,b))}')
