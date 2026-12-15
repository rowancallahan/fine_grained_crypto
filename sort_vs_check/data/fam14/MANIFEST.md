# fam14 chunk manifest (search data, not proofs)

Each tender runs `./tender.sh n w B 3 lo hi` (4 workers), which exits 1 unless every chunk in [lo,hi) printed RESULT. Coverage: A = chunks [0,38630) of (3 keys, 2 bits, budget 12), B = [0,82888) of (2 keys, 3 bits, budget 11), split depth 3.

| id | n | w | B | d | lo | hi | branch | status | nodes | found |
|---|---|---|---|---|---|---|---|---|---|---|
| A0 | 3 | 2 | 12 | 3 | 0 | 3220 | tender/k8-fam14-A0 | done (verified 3220/3220 RESULT, 3 runs) | 1568429742 | 0 |
| A1 | 3 | 2 | 12 | 3 | 3220 | 6440 | tender/k8-fam14-A1 | done (verified 3220/3220 RESULT, several runs) | 961729496 | 0 |
| A2 | 3 | 2 | 12 | 3 | 6440 | 9660 | tender/k8-fam14-A2 | done (verified 3220/3220 RESULT) | 1356524011 | 0 |
| A3 | 3 | 2 | 12 | 3 | 9660 | 12880 | tender/k8-fam14-A3 | done (verified 3220/3220 RESULT) | 1050628401 | 0 |
| A4 | 3 | 2 | 12 | 3 | 12880 | 16100 | tender/k8-fam14-A4 | done (verified 3220/3220 RESULT, 3 runs) | 996000088 | 0 |
| A5 | 3 | 2 | 12 | 3 | 16100 | 19320 | tender/k8-fam14-A5 | done (verified 3220/3220 RESULT) | 1235512601 | 0 |
| A6 | 3 | 2 | 12 | 3 | 19320 | 22540 | tender/k8-fam14-A6 | done (verified 3220/3220 RESULT, 4 runs) | 1078984627 | 0 |
| A7 | 3 | 2 | 12 | 3 | 22540 | 25760 | tender/k8-fam14-A7 | done (verified 3220/3220 RESULT, 2 runs) | 1069917887 | 0 |
| A8 | 3 | 2 | 12 | 3 | 25760 | 28980 | tender/k8-fam14-A8 | done (verified 3220/3220 RESULT, 2 runs) | 1010381860 | 0 |
| A9 | 3 | 2 | 12 | 3 | 28980 | 32200 | tender/k8-fam14-A9 | done (verified 3220/3220 RESULT, 3 runs) | 1006466760 | 0 |
| A10 | 3 | 2 | 12 | 3 | 32200 | 35420 | tender/k8-fam14-A10 | done (verified 3220/3220 RESULT) | 1408203081 | 0 |
| A11 | 3 | 2 | 12 | 3 | 35420 | 38630 | tender/k8-fam14-A11 | done (verified 3210/3210 RESULT) | 511243424 | 0 |
| B0 | 2 | 3 | 11 | 3 | 0 | 41444 | tender/k8-fam14-B0 | done (verified 41444/41444 RESULT, 3 runs) | 4845265694 | 0 |
| B1 | 2 | 3 | 11 | 3 | 41444 | 82888 | tender/k8-fam14-B1 | done (verified 41444/41444 RESULT, 3 runs) | 5403592228 | 0 |

## Result A (search-checked, NOT a proof)
All 38630 depth-3 chunks of (3 keys, 2 bits, budget 12) verified complete across A0–A11 (union of pushed logs per range, each chunk
with a RESULT line), total ≈ 1.32e10 nodes, FOUND = 0: no SL family with ≤ 12 classes contains the outputs of the 3-key 2-bit
sorter (relative to fam.cpp's search space and pruning, see README). Consistent with proved SortFamBound 3 2 12; search gives 13.

## Result B (search-checked, NOT a proof)
All 82888 depth-3 chunks of (2 keys, 3 bits, budget 11) verified complete across B0–B1, ≈ 1.02e10 nodes, FOUND = 0: no SL family
with ≤ 11 classes contains the outputs of the 2-key 3-bit sorter (relative to fam.cpp). Search-checked SortFamBound 2 3 12
(proved: 10 by 4w−2; 12 = kernel-proved two-key 4w on main). All 14 tenders archived.
