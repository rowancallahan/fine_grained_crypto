"""Decompose the best bottom kill of a two-key circuit into: D-classes made trivial, D-classes merged into a
T-class, D-classes merged with each other.  Also tests whether the image of each D-class under the best
substitution is new (not equal up to complement to any T-class).  usage: python3 kill_decomp.py file.json"""
import sys, json
sys.argv = [sys.argv[0], sys.argv[1]]
src = open(__file__.replace('kill_decomp.py', 'kill_file.py')).read().split("if __name__")[0]
exec(src)
n0, best, bestc, nT = kill(fam)
ca, cb = best[1]
cls = {}
for k, f in enumerate(fam):
    if triv(f): continue
    cls.setdefault(norm(f), k)
D = [f for f in cls if depends_bottom(f)]; Tn = [f for f in cls if not depends_bottom(f)]
Tset = set(Tn)
img = {f: norm(compose(f, ca, cb)) for f in D}
trivial = [f for f in D if triv(img[f])]
toT = [f for f in D if not triv(img[f]) and img[f] in Tset]
rest = [f for f in D if not triv(img[f]) and img[f] not in Tset]
newcls = {img[f] for f in rest}
print(f"{sys.argv[1]}: N={n0} |T-classes|={len(Tn)} |D-classes|={len(D)} best kill={best[0]}: "
      f"D->trivial {len(trivial)}, D->merge into T {len(toT)}, D->among themselves {len(rest)-len(newcls)} "
      f"(D-images that are new classes: {len(newcls)})")
