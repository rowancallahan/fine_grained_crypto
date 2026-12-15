# NAND per-key elimination data (data/nand/keyelim.py)

B2 sorters from origin/lead/machine-motif (data/machine/circuits/sort_n_w.json) mapped to NAND
(lazy polarity, 1 gate for AND/NAND/ANDN-type, 4 for XOR; NOT shared; all verified sorters).
Restrict key k to 0^w or 1^w; count distinct non-input non-constant gate FUNCTIONS (f, not-f
separate) before minus after, min/max over (k,c). "class" = same, up to complement.

| n | w | NAND gates | distinct funcs | classes | eliminated funcs min/max | eliminated classes min/max | 5w-1 | 2w |
|---|---|---|---|---|---|---|---|---|
| 3 | 1 | 14 | 14 | 9 | 8/9 | 5/5 | 4 | 2 |
| 3 | 2 | 77 | 56 | 45 | 31/35 | 26/27 | 9 | 4 |
| 3 | 3 | 156 | 120 | 99 | 66/75 | 54/65 | 14 | 6 |
| 3 | 4 | 213 | 168 | 140 | 92/105 | 76/92 | 19 | 8 |
| 4 | 1 | 22 | 22 | 14 | 8/9 | 5/5 | 4 | 2 |
| 4 | 2 | 127 | 92 | 74 | 32/35 | 26/28 | 9 | 4 |
| 4 | 3 | 260 | 199 | 161 | 66/80 | 54/62 | 14 | 6 |
| 5 | 2 | 155 | 134 | 102 | 22/29 | 21/24 | 9 | 4 |
| 6 | 2 | 196 | 174 | 126 | 22/40 | 21/24 | 9 | 4 |

Caveat: these circuits are far from optimal (proved NAND lower bound for n=3,w=2 is 15 vs 77
gates here), so "min over circuits" is NOT measured; the numbers only show that the functions/
classes ratio is 1.2-1.5 (polarity duplicates plus negated inputs) and that for typical circuits
a key kills >> 5w-1 functions. For n=2 everything but the identity dies (degenerate).
