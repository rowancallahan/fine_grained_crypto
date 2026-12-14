# Independent verification of keyfix claims

Checker: `verify_sl.py` (own bitset truth tables; does not import kf.py/blockzero). Checks SL validity (gate inputs earlier wires/const 0),
that every sorter output position (i,j) is exactly a wire of the family (also up to complement), N, and loss per restriction
(restrict tables to the sub-cube, classes up to complement, minus const / +-projections of free vars).
Sanity: network sorters (kf.network_sorter, N=36 / 60) pass; a gate-corrupted family gives sorter_exact=False; bad wire index is rejected (crash).
Commands: `python3 verify_sl.py adv_N_W_S.json [--all] [--single]`; generators: `kadv.py 3 2 0 4`, `kadv.py 3 3 0 3`, `kadv.py 4 2 0 3`, `kadv_all.py <n w s0 s1>`.

## Claim 1 (designated key := 0^w loses exactly 2w): HOLDS (for the designated key only)
| file | n,w | N | loss(key n-1 := 0^w) | 2w |
|---|---|---|---|---|
| adv_3_2_0 | 3,2 | 327 | 4 | 4 |
| adv_3_3_0 | 3,3 | 695 | 6 | 6 |
| adv_4_2_0 | 4,2 | 759 | 4 | 4 |
| adv_3_2_1 | 3,2 | 318 | 8 (not 2w) | 4 |
| adv_3_2_3 | 3,2 | 337 | 6 (not 2w) | 4 |
All SL-valid, sorter present exactly. My numbers equal kadv.py's printed numbers (kadv.py reruns reproduce 4/6/4; some seeds fail to build).
Other extreme fixings of the same families lose a lot (these are designed against one key only), e.g. adv_3_2_0:
k0:=00 256, k0:=11 224, k1:=00 256, k1:=11 226, k2:=11 41. adv_3_3_0: k0 426/362, k1 504/491, k2:=111 33. adv_4_2_0: k0 309/290, k1 339/314, k2 334/362, k3:=11 13.
Even the designated key with other values: adv_3_2_0 key2 := 01,10,11 loses 26,13,41.

## Claim 2 (all extreme key fixings lose <= ~2w simultaneously): NOT REPRODUCED
kadv_all.py never produces a family here: every seed fails with `RuntimeError('mand failed')`
(tried (n,w) = (2,2),(2,3),(3,2) seeds 0-99,(3,3),(4,2); for w=1 it crashes with a traceback). No advall_*.json exists on the branch.
The file is marked work in progress; there is no verified family, hence no numbers. For reference a plain network sorter loses 18-24
under each extreme fixing (n=3,w=2: 24,20,21,22,18,22; N=36), far above 2w. Verdict: unverified / unsupported.

## Single-variable fixing (all variables, both bits)
"trivialised" = output positions that were non-trivial before and become const/+-projection of a free variable.
| family | min loss | max loss | max #trivialised outputs | max(loss - trivialised) |
|---|---|---|---|---|
| adv_3_2_0 (N=327) | 1 | 128 | 1 | 127 |
| adv_3_3_0 (N=695) | 1 | 169 | 1 | 169 |
| adv_4_2_0 (N=759) | 1 | 199 | 1 | 199 |
| net 3,2 (N=36) | 3 | 12 | 1 | 11 |
| net 4,2 (N=60) | 3 | 12 | 1 | 11 |
Hypothesis loss <= #trivialised + 1 or 2 per variable: FALSE in every family tested. In adv_3_2_0 variables of the
designated key (4,5) lose 2,8 / 1,9 with 1,1 / 0,0 trivialised; all other variables lose 93-128. adv_3_3_0 key-2 variables lose
2,11 / 1,2 / 1,3 (6:=1 loses 11 with 1 trivialised, violating +2); network sorters lose up to 12 with <=1 trivialised.
Per-variable lists: `python3 verify_sl.py adv_3_2_0.json --single`.
