# SEMANTIC kill (dead-code-eliminated image) on capping and natural families

Scripts: `semantic.py fam.json` (per-fixing numbers), `semantic_all.py` (all tables; output `semantic_out.txt`, 13 s).
Fixing rho = key k := 0^w or 1^w. Image S|rho = gates in construction order with restricted truth tables, classes up to complement.
Targets = classes of the residual (n-1)-key sorter outputs (computed independently from the restricted assignments).
M_dce = classes kept by backward cone from targets, each class derived by its first gate; kill'_dce = N - M_dce (lower bound on kill').
Greedy refinement (drop any kept class while targets stay derivable from kept classes + trivial ones; `kgr` in `semantic.py` output) lowers M by 0-8 on masked families
and 0 on natural ones, so kill'_greedy >= kill'_dce; conclusions unchanged (numbers below are kill'_dce).

## (1) Capping families (designated key = last key), kill (ordinary) / kill'_dce, side 0^w / 1^w
| family | N | 2w | 4w-2 | capped key ordinary | capped key kill'_dce | best other key kill'_dce (min over keys, sides) |
|---|---|---|---|---|---|---|
| two_3_2_42 | 437 | 4 | 6 | 4 / 4 | 47 / 40 | 368 |
| two_3_3_1 | 718 | 6 | 10 | 6 / 6 | 105 / 104 | 517 |
| two_4_2_0 | 680 | 4 | 6 | 4 / 4 | 58 / 67 | 297 |
| adv_3_2_0 | 327 | 4 | 6 | 4 / 41 | 48 / 208 | 266 |
| adv_3_2_1 | 318 | 4 | 6 | 8 / 35 | 290 / 290 | 253 |
| adv_3_2_3 | 337 | 4 | 6 | 6 / 47 | 111 / 238 | 253 |
| adv_3_3_0 | 695 | 6 | 10 | 6 / 33 | 108 / 398 | 448 |
| adv_4_2_0 | 759 | 4 | 6 | 4 / 13 | 69 / 98 | 350 |
Full per-key table: `semantic_out.txt`.

Verdict: YES, kill'_dce on the capped key far exceeds 2w and 4w-2: 40-105 on the two-sided families (10x-26x of 4w-2... e.g. 47 vs 6, 105 vs 10, 58 vs 6),
up to 398 on adv. The cap 2w is an artifact of the ordinary count: the masked image still contains ~390 (of 437) classes, but the residual sorter needs only
~48 of them (the masked junk classes are untouched by the fixing yet dead after it). Semantically, dead classes die, so the capped key is no cheaper.
(Caveat: kill'_dce is a lower bound for kill'; real kill' can only be larger.)

## (2) Trade-off. Best sorter sizes used (min N over layermenu best_*/ls_* and keyfix plain_*, opt): (3,2) 30 (ls_3_2_s0), (3,3) 54 (plain_3_3), (4,2) 55.
(The task suggested (3,2) <= 30 / (3,3) 55-64 / (4,2) 50-55; these are the verified-by-script N values.) overhead = N - Nbest; cheapest key = min over keys of max over sides.
| family | overhead | overhead / w | cheapest-key ordinary kill | overhead+kill (vs 4w-2) | cheapest-key kill'_dce | overhead+kill' |
|---|---|---|---|---|---|---|
| two_3_2_42 | 407 | 203 | 4 | 411 | 47 | 454 |
| two_3_3_1 | 664 | 221 | 6 | 670 | 105 | 769 |
| two_4_2_0 | 625 | 313 | 4 | 629 | 67 | 692 |
| adv_3_2_1 | 288 | 144 | 35 | 323 | 263 | 551 |
| adv_3_2_0 | 297 | 149 | 41 | 338 | 208 | 505 |
| adv_3_3_0 | 641 | 214 | 33 | 674 | 398 | 1039 |
| adv_4_2_0 | 704 | 352 | 13 | 717 | 98 | 802 |
| gen_* (chain mask, no cap) | 258-1707 | 86-854 | 39-234 | 481-1746 | 160-383 | 534-1867 |
kill + overhead >= 4w-2 always, by a margin of >= 40x (at least 323 vs 6 at (3,2), 670 vs 10 at (3,3), 629 vs 6 at (4,2)). Minimum overhead per masked key bit: 144 (adv_3_2_1, (3,2)),
~214 at (3,3), ~313 at (4,2); the capped-both-sides two_* families pay 203 / 221 / 313 per bit. Capping a key to 2w costs two orders of magnitude more in size than it saves.

## (3) Natural families (kill / kill'_dce, worst fixing over all extreme fixings; N)
| family | N | max ordinary | min ordinary | kill'_dce range | 4w-2 |
|---|---|---|---|---|---|
| plain_3_2 / best_3_2 | 33 | 22 | 17 | 22 | 6 |
| ls_3_2_s0 | 30 | 19 | 16 | 19-20 | 6 |
| plain_3_3 / best_3_3 | 54 / 57 | 36-38 | 25-28 | 36-38 | 10 |
| plain_4_2 / best_4_2 | 55 | 22 | 18 | 22 | 6 |
| best_4_3 / ls_4_3 | 93-95 | 38 | 25-26 | 38-39 | 10 |
For natural (minimal) families kill'_dce = N - (size of residual sorter) is essentially the same for every fixing (e.g. 22 at (3,2)/(4,2): N - 11, the (2,2) residual) and
slightly above the ordinary kill (by 0-8); i.e. semantic accounting changes nothing there, and the kill is >= 3.2x of 4w-2.
