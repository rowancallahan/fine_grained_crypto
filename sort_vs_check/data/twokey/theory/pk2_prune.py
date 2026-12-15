"""pk2_prune.py in.json out.json : keep only the live cone of the (matched) sorter outputs; writes 'outputs' wire indices."""
import sys, json; sys.path.insert(0, '.')
import pk2_lib as L
n, w, g, _ = L.load(sys.argv[1]); C = L.Ctx(n, w); T = C.tables(g); m = C.match(T); need = sorted(C.cone(g, m)); V = C.V
new = {i: i for i in range(V)}; ng = []
for k, x in enumerate(need): new[x] = V + k; op, a, b = g[x - V]; ng.append([list(op), new[a] if a >= 0 else a, new[b] if b >= 0 else b])
json.dump(dict(n=n, w=w, gates=ng, outputs=[new[x] for x in m]), open(sys.argv[2], 'w'))
