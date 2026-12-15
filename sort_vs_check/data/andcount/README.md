# AND-count (multiplicative complexity) side model

Scripts: `mc.py` (exact MC by SAT: AND gates with GF(2)-affine inputs/outputs; `python mc.py {check|sort} n w k`, run under `timeout 118`),
`run.sh` (k sweep), `deg.py` (ANF degrees), `verify.py` (checks the (n-1)w+(n-2) checker on all inputs). Raw logs in `out/`.
Keys sorted ascending, bit 0 = MSB. Timeout = unknown (not evidence).

## Matrix (MC = AND count; XOR/NOT free)
| n,w | MC(check) | MC(sort) | verdict sort vs check | rank LB (n-1)w | deg(check) | deg(sort) |
|---|---|---|---|---|---|---|
| 2,1 | 1 | 1 | equal | 1 | 2 | 2 |
| 3,1 | 1 | 2 | sort > check | 2 | 2 | 3 |
| 4,1 | 3 | 4 | sort > check | 3 | 4 | 4 |
| 2,2 | 2 | 3 | sort > check | 2 | 3 | 3 |
| 2,3 | 3 | 4 or 5 (3 UNSAT, 4 timeout, 5 SAT) | sort > check | 3 | 4 | 4 |
| 3,2 | 3..5 (2 UNSAT, 3,4 timeout, 5 SAT) | 4..9 (3 UNSAT, 4 timeout, 9 upper) | undecided | 4 | 5 | 5 |
| 2,4 | 4 (upper; 3 timeout) | <=7 (lead construction), >=4 | likely > | 4 | 5 | 5 |
| 3,3 | <=7 | <=15 | undecided | 6 | 7 | 7 |
(2,1): both 1 (single AND). No cell found where MC(sort) < MC(check); equality only at (2,1).
The checker upper bound (n-1)w+(n-2) was verified on all inputs (`verify.py`: (2,2),(3,2),(3,3),(4,2),(2,4),(5,1)). It is NOT optimal at w=1:
MC(check) = 1,3 for n=3,4 versus formula 3,5 (sorted 1-bit strings are the n+1 monotone vectors), so the formula is not tight; the machine-lead checker counts are upper bounds only.

## Gap analysis
* Rank bound: MC(sort) >= (n-1)w (PhiLayerOut dBound_layers). Degree: sorter max degree (n-1)w+1 gives >= (n-1)w too; checker degree is (n-1)w+1 for n=2 and
  lower otherwise (n=3: 2,5,7 at w=1,2,3; n=4: 4,8 at w=1,2), so degree gives MC(check) >= deg-1 only. Neither separates sorter from checker at n=2: for n=2 both bounds equal w = MC(check) exactly.
  Hence NO known tool (rank, degree, either alone) gives MC(sort) > MC(check) at n=2; the data show it (w=2: 3>2; w=3: >=4>3) but the separating argument is a missing
  extra +1 beyond (n-1)w, e.g. the minimum bit and the maximum bit cannot both be obtained from the same w ANDs. Combined rank+degree bound was not computed here.
* Provable cleanly: MC(sort(n,w)) >= (n-1)w, MC(check(2,w)) <= w, MC(sort(2,w)) <= 2w-1 (w>=2). Empirically MC(sort(2,2)) = 3 = 2w-1 > w. A rigorous all-w statement
  "MC(sort(2,w)) > w" is not proved here; SAT evidence for w=1 (equal), w=2,3 (strict).
* At w=1 the separation (3,1): 2 > 1 and (4,1): 4 > 3 is exact vs exact.

## Link to the main statement (B2 gates)
B2 size >= AND count, so an AND-count lower bound transfers. Separation in B2 needs MC(sort) > (n-1)(4w-3)+(n-2) (B2 checker). Since MC(sort) <= ~#comparators*(2w-1)
(and exactly ~2w-1 for n=2 against 4w-3 B2 gates), AND-count alone cannot separate: the checker's B2 cost 4w-3 per comparator exceeds the sorter's AND count 2w-1 per comparator,
so MC(sort) <= (n-1)(2w-1)*(#comparators ratio) is far below the B2 checker. XOR gates must be charged for any B2 separation.
