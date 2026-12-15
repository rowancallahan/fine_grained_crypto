# HYPMIN: which sorter-semantics hypothesis rules out drop <= 3 / <= 4 (w = 1 column model)

Scripts: `hypmin/hypmin.py` (SAT builder, pysat Glucose4), `run*.py` drivers, `abstract_sub.py`; raw outputs `hypmin/o*.txt`.
Model: variables x, y_1..y_n (point p: bit0 = x, bit t = y_t). Family S = K distinct non-atom truth tables, each the NAND of two
earlier wires (atoms 0,1,x,y_t or earlier members). Drop = K - #distinct non-atom functions of S|x:=0.
Baseline PerBit hypotheses (H0) always on in the zero model: some member mo <= x, and a witness member that changes on an x-flip at a
point with x=1, mo=0. Thresholds T_r = "at least r of the n+1 bits"; min output = T_{n+1}, 2nd smallest = T_n, max = T_1.
WLOG pruning (sound): every member is used, required, mo, or witness (deleting an unused member never raises the drop); gates sorted by
max input index. "d<=3 UNSAT at K" means no family with exactly K members and drop <= 3 (solver call <= 110 s).
Since extra x-free members never hurt, min drop is not monotone in K only through merges; we scan K upward.

## Results, zero restriction (x := 0)
| hypothesis set | n=2: min drop (K searched) | n=3 |
|---|---|---|
| H0 (abstract) | 3 (K=3..9; attained, e.g. n=1 family above) | - |
| (i') min + member f with f\|x=0 = AND(y) | 3 (K=5..9) | - |
| mo = T_{n+1} only | 3 (K=4..11) | - |
| 2nd only (T_n) | 3 (K=7..9) | - |
| min + max | 4: d<=3 UNSAT K<=12, d<=4 SAT K=8..12 | 3 at K=12 (SAT) -> fails |
| (i) min + 2nd | 4 at K=9, **3 at K=10..15** | 4 at K=12, **3 at K=13,14** -> fails |
| min + 2nd + 3rd | d<=3 UNSAT K<=13; d<=4 UNSAT K<=12 (K=13 timeout); 5 found K=14 | d<=3 UNSAT K<=12, d<=4 UNSAT K<=11 |
| min + 2nd + max | d<=3, d<=4 UNSAT K<=12 | d<=3, d<=4 UNSAT K<=12 |
| (ii) all T_1..T_{n+1} | no family at all for K<=12 (needs K>=13); d<=3 UNSAT K<=13; d<=4 UNSAT K<=12; **min found 5** (K=13,14,15) | too large for SAT |

Answer. The abstract and (i'), (i) fail: with the min output and the 2nd-min output only, drop 3 exists at n=2 (K=10) and n=3 (K=13).
Min+max also fails at n=3. Three consecutive outputs (min, 2nd, 3rd), or min, 2nd, max, or all ranks, give no drop <= 3 (and none <= 4
in the searched K) at n=2 and n=3: smallest hypothesis tested that works = three rank outputs (the two lowest plus a third; the 3rd or the
max). Full sorter at n=2: min drop 5 (matches real-circuit data >= 5). Caveat: UNSAT is only up to the stated K (<= 13 at n=2, <= 12
at n=3); no all-K proof. n=3 for the full set is out of reach (needs K ~ 20+).
Extremal family (n=1, drop 3, real 2-key sorter): {NAND(x,y), ~x, ~y, AND(x,y)=NAND(c,c)}; n=2 examples in `o2_n2_min+2nd.txt`.

## Fanout hypothesis (Zwick style), option (2)
Formalised as F2: every input atom (x, y_t) has >= 2 distinct member readers of the form NAND(a,h), h != a (inverters do not count).
It does kill the abstract 4-member family (y has one non-inverter reader c = NAND(x,y)), but it does NOT raise the min drop: n=1 min 3 (family
{NAND(x,y), ~y, ~x, AND}), n=2 H0 / min / min+2nd with F2 have the same drop-3 families (`o5_n2_*_zero_1.txt`: drop 3 at K=9 for H0 and min,
K=10 for min+2nd). So F2 is not a substitute for the extra rank outputs.

## Pair / substitution option (4)
Abstract family under x := 0, 1, y, ~y (`abstract_sub.py`): drop exactly 3 in all four cases (merges of ~y, c, mo, d into one non-atom or atoms).
So no x <- q-type substitution helps the abstract family.
SAT with x := y_1 (n=2): min / min+2nd still drop 3 (K=10..12); full ranks: d<=3 UNSAT through K=12, drop 4 found at K=11,12. x := ~y_1
has no atom-image collapse issue for the abstract family either (drop 3). Stockmeyer pair (x <- y_2, y_1 <- ~y_2) at n=2 leaves one free
variable, so at most 1 non-atom image: drop >= K-1, trivially huge, not informative; n >= 3 needed (not run; the image atom set must exclude
y_1's image ~y_2 which is not an atom, handled in `build(sub='pair')`). Substituting a non-atom (~q) keeps the family NAND-closed but ~q
is not an atom of the residual, so ~q counts as a member there if present.
