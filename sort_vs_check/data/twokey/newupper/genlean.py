import json, sys
def gen(path, name, doc):
    c = json.load(open(path)); V = c['inputs']; out = []
    B = lambda x: 'true' if x else 'false'
    def ref(x): return f"(.input ⟨{x}, by decide⟩)" if x < V else f"(.gate ⟨{x - V}, by decide⟩)"
    out.append(f"/-- {doc} -/\ndef {name} : Circuit (fullSignature 2 Bool) ({c['n']} * {c['w']}) ({c['n']} * {c['w']}) :=\n  ⟨Program.empty")
    for t, a, b in c['gates']:
        out.append(f"    |>.gate (g2 (fun a b => cond a (cond b {B(t[3])} {B(t[2])}) (cond b {B(t[1])} {B(t[0])})) {ref(a)} {ref(b)})")
    out[-1] += ","
    o = c['outputs']; lines = []
    for k, x in enumerate(o[:-1]): lines.append(f"      if k.val = {k} then {ref(x)} else")
    lines.append(f"      {ref(o[-1])}⟩")
    out.append("    fun k =>\n" + "\n".join(lines))
    out.append(f"\ntheorem {name}_correct : Sorts B2 {name} := by decide +kernel\ntheorem {name}_size : {name}.size = {len(c['gates'])} := by decide +kernel\n")
    return "\n".join(out)
hdr = """module

public import SortVsCheck.Defs
public import SortVsCheck.SmallCases

/-!
# New upper-bound sorters found by annealing

Explicit `B₂` sorters with fewer gates than the previously best known ones
(`SORT(2,4) ≤ 24` vs 25, `SORT(3,3) ≤ 50` vs 54); correctness and size by `decide +kernel`.
-/

@[expose] public section

namespace SortVsCheck.NewUpper
open Cslib.Circuits SortVsCheck SortVsCheck.SmallCases

"""
d = 'data/twokey/newupper/'
s = hdr + gen(d + 'circ_2_4_N24_s1.json', 'sort24', 'Two 4-bit keys sorter (24 gates).') + "\n" + gen(d + 'circ_3_3_N50_s4.json', 'sort33', 'Three 3-bit keys sorter (50 gates).') + "\nend SortVsCheck.NewUpper\n"
open('SortVsCheck/Tiny/NewUpper.lean', 'w').write(s)
