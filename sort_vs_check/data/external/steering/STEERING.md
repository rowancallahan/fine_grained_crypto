# Steering functions and per-bit loss in NAND sorters (n keys, w bits)

Scripts: `steer.py` (circuits, verification, measurement), `rank_identity.py`, `report.py`; raw: `out/cell_n_w.json`.
Conventions: bit j=0 is the MSB; out_0 = min (ascending); a key's bits z; context 'prefix': key k's top j bits forced 0 (the rank-identity setting), then x = bit j set to c.
Evaluation: truth vectors on a fixed sample of 2^16 inputs (mixture: uniform / keys with random zero-prefix depth / few distinct values / near-equal keys), 64-bit hash equality; EXACT (all 2^(nw) inputs) for (3,4) only [(3,5)=2^15 also exhaustive]. Evidence, not proof, for the other cells.
Definitions (per circuit, key k, bit j):
- strict_c: #gates non-constant, non-literal before and constant after x:=c. merge_c: M(before)-M(after), M = #distinct non-constant non-literal functions (so counts merges and deaths to literals).
- S: #distinct (up to complement) gate functions f with f|x=0 != f|x=1. d_f = f|x=1 XOR f|x=0. S': those with d_f == [m=r] exactly for some r (m = #other keys with top j+1 bits zero), i.e. pure steering. S'': d_f nonzero and d_f implies [m=r] (x AND [m=r] AND stuff). sel: #distinct r for which an exact selector gate exists (max n). out_exact: #ranks r whose output bit out_r[j] has d == [m=r] (rank identity on the circuit; max n).
- 'min' columns are over all n keys; main columns for the last key k=n-1.

Rank identity (`rank_identity.py`): exhaustive for n+1 in {2,3,4} keys, w<=3, all j, r: 33552 cases, 0 violations (rank 0 = min; r indexes sorted ascending; m counts the OTHER keys with top j+1 bits 0).

## Verification of circuits

- (3,4) netA(3cmp): 123 gates, exhaustive 2^12: OK; measurement sample 4096 (exhaustive)
- (3,4) netB(3cmp): 123 gates, exhaustive 2^12: OK; measurement sample 4096 (exhaustive)
- (3,4) bucket_best: 551 gates, exhaustive 2^12: OK; measurement sample 4096 (exhaustive)
- (3,4) bucket_fa: 616 gates, exhaustive 2^12: OK; measurement sample 4096 (exhaustive)
- (3,5) netA(3cmp): 156 gates, exhaustive 2^15: OK; measurement sample 32768 (exhaustive)
- (3,5) netB(3cmp): 156 gates, exhaustive 2^15: OK; measurement sample 32768 (exhaustive)
- (3,5) bucket_best: 1240 gates, exhaustive 2^15: OK; measurement sample 32768 (exhaustive)
- (3,5) bucket_fa: 1376 gates, exhaustive 2^15: OK; measurement sample 32768 (exhaustive)
- (3,8) netA(3cmp): 255 gates, exhaustive 2^24: OK; measurement sample 65536 (sampled)
- (3,8) netB(3cmp): 255 gates, exhaustive 2^24: OK; measurement sample 65536 (sampled)
- (3,8) bucket_best: 11227 gates, exhaustive 2^24: OK; measurement sample 65536 (sampled)
- (3,8) bucket_fa: 12368 gates, exhaustive 2^24: OK; measurement sample 65536 (sampled)
- (4,8) netA(5cmp): 425 gates, random+structured 200064 samples: OK; measurement sample 65536 (sampled)
- (4,8) netB(6cmp): 510 gates, random+structured 200064 samples: OK; measurement sample 65536 (sampled)
- (4,8) bucket_best: 15984 gates, random+structured 200064 samples: OK; measurement sample 65536 (sampled)
- (4,8) bucket_fa: 17890 gates, random+structured 200064 samples: OK; measurement sample 65536 (sampled)
- (5,8) netA(9cmp): 765 gates, random+structured 200064 samples: OK; measurement sample 65536 (sampled)
- (5,8) netB(9cmp): 765 gates, random+structured 200064 samples: OK; measurement sample 65536 (sampled)
- (5,8) bucket_best: 22782 gates, random+structured 200064 samples: OK; measurement sample 65536 (sampled)
- (5,8) bucket_fa: 22782 gates, random+structured 200064 samples: OK; measurement sample 65536 (sampled)

## Per-bit table (key k=n-1, prefix context)

| cell | circuit | size | j | strict x:=0 | strict x:=1 | merge x:=0 | merge x:=1 | min-over-keys strict0 / merge0 | S | S' | S'' | sel | out_exact |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| (3,4) | netA(3cmp) | 123 | 0 | 12 | 1 | 12 | 9 | 10 / 11 | 66 | 3 | 6 | 3/3 | 3/3 |
| (3,4) | netA(3cmp) | 123 | 1 | 12 | 0 | 16 | 6 | 10 / 15 | 55 | 3 | 7 | 3/3 | 3/3 |
| (3,4) | netA(3cmp) | 123 | 2 | 12 | 0 | 16 | 6 | 12 / 16 | 40 | 3 | 8 | 3/3 | 3/3 |
| (3,4) | netA(3cmp) | 123 | 3 | 10 | 2 | 14 | 9 | 10 / 14 | 22 | 3 | 11 | 3/3 | 3/3 |
| (3,4) | netB(3cmp) | 123 | 0 | 6 | 2 | 10 | 10 | 6 / 10 | 66 | 3 | 7 | 3/3 | 3/3 |
| (3,4) | netB(3cmp) | 123 | 1 | 6 | 0 | 11 | 4 | 6 / 11 | 55 | 3 | 8 | 3/3 | 3/3 |
| (3,4) | netB(3cmp) | 123 | 2 | 6 | 0 | 11 | 4 | 6 / 11 | 41 | 3 | 10 | 3/3 | 3/3 |
| (3,4) | netB(3cmp) | 123 | 3 | 5 | 1 | 11 | 5 | 5 / 11 | 24 | 3 | 21 | 3/3 | 3/3 |
| (3,4) | bucket_best | 551 | 0 | 26 | 75 | 108 | 109 | 26 / 108 | 141 | 3 | 28 | 3/3 | 3/3 |
| (3,4) | bucket_best | 551 | 1 | 23 | 38 | 50 | 52 | 23 / 50 | 86 | 7 | 17 | 3/3 | 3/3 |
| (3,4) | bucket_best | 551 | 2 | 27 | 16 | 22 | 24 | 27 / 22 | 56 | 15 | 18 | 3/3 | 3/3 |
| (3,4) | bucket_best | 551 | 3 | 44 | 3 | 7 | 9 | 44 / 7 | 32 | 30 | 30 | 3/3 | 3/3 |
| (3,4) | bucket_fa | 616 | 0 | 43 | 60 | 107 | 101 | 39 / 107 | 185 | 5 | 30 | 3/3 | 3/3 |
| (3,4) | bucket_fa | 616 | 1 | 32 | 31 | 49 | 50 | 32 / 45 | 107 | 9 | 19 | 3/3 | 3/3 |
| (3,4) | bucket_fa | 616 | 2 | 32 | 13 | 21 | 22 | 32 / 19 | 65 | 17 | 20 | 3/3 | 3/3 |
| (3,4) | bucket_fa | 616 | 3 | 47 | 2 | 7 | 8 | 47 / 6 | 35 | 32 | 32 | 3/3 | 3/3 |
| (3,5) | netA(3cmp) | 156 | 0 | 12 | 1 | 12 | 9 | 10 / 11 | 83 | 3 | 6 | 3/3 | 3/3 |
| (3,5) | netA(3cmp) | 156 | 1 | 12 | 0 | 16 | 6 | 10 / 15 | 72 | 3 | 7 | 3/3 | 3/3 |
| (3,5) | netA(3cmp) | 156 | 2 | 12 | 0 | 16 | 6 | 10 / 15 | 57 | 3 | 7 | 3/3 | 3/3 |
| (3,5) | netA(3cmp) | 156 | 3 | 12 | 0 | 16 | 6 | 12 / 16 | 42 | 3 | 8 | 3/3 | 3/3 |
| (3,5) | netA(3cmp) | 156 | 4 | 10 | 2 | 14 | 9 | 10 / 14 | 24 | 3 | 12 | 3/3 | 3/3 |
| (3,5) | netB(3cmp) | 156 | 0 | 6 | 2 | 10 | 10 | 6 / 10 | 83 | 3 | 7 | 3/3 | 3/3 |
| (3,5) | netB(3cmp) | 156 | 1 | 6 | 0 | 11 | 4 | 6 / 11 | 72 | 3 | 8 | 3/3 | 3/3 |
| (3,5) | netB(3cmp) | 156 | 2 | 6 | 0 | 11 | 4 | 6 / 11 | 58 | 3 | 8 | 3/3 | 3/3 |
| (3,5) | netB(3cmp) | 156 | 3 | 6 | 0 | 11 | 4 | 6 / 11 | 44 | 3 | 10 | 3/3 | 3/3 |
| (3,5) | netB(3cmp) | 156 | 4 | 5 | 1 | 11 | 5 | 5 / 11 | 27 | 3 | 24 | 3/3 | 3/3 |
| (3,5) | bucket_best | 1240 | 0 | 50 | 161 | 220 | 215 | 50 / 220 | 311 | 3 | 59 | 3/3 | 3/3 |
| (3,5) | bucket_best | 1240 | 1 | 43 | 88 | 106 | 106 | 43 / 106 | 200 | 7 | 32 | 3/3 | 3/3 |
| (3,5) | bucket_best | 1240 | 2 | 41 | 44 | 50 | 52 | 41 / 50 | 142 | 15 | 25 | 3/3 | 3/3 |
| (3,5) | bucket_best | 1240 | 3 | 53 | 18 | 22 | 24 | 53 / 22 | 104 | 31 | 34 | 3/3 | 3/3 |
| (3,5) | bucket_best | 1240 | 4 | 92 | 3 | 7 | 9 | 92 / 7 | 64 | 62 | 62 | 3/3 | 3/3 |
| (3,5) | bucket_fa | 1376 | 0 | 83 | 130 | 219 | 205 | 79 / 219 | 403 | 5 | 61 | 3/3 | 3/3 |
| (3,5) | bucket_fa | 1376 | 1 | 60 | 73 | 105 | 106 | 60 / 97 | 245 | 9 | 34 | 3/3 | 3/3 |
| (3,5) | bucket_fa | 1376 | 2 | 50 | 37 | 49 | 50 | 50 / 45 | 163 | 17 | 27 | 3/3 | 3/3 |
| (3,5) | bucket_fa | 1376 | 3 | 58 | 15 | 21 | 22 | 58 / 19 | 113 | 33 | 36 | 3/3 | 3/3 |
| (3,5) | bucket_fa | 1376 | 4 | 95 | 2 | 7 | 8 | 95 / 6 | 67 | 64 | 64 | 3/3 | 3/3 |
| (3,8) | netA(3cmp) | 255 | 0 | 12 | 1 | 12 | 9 | 10 / 11 | 134 | 3 | 6 | 3/3 | 3/3 |
| (3,8) | netA(3cmp) | 255 | 1 | 12 | 0 | 16 | 6 | 10 / 15 | 123 | 3 | 7 | 3/3 | 3/3 |
| (3,8) | netA(3cmp) | 255 | 2 | 12 | 0 | 16 | 6 | 10 / 15 | 108 | 3 | 7 | 3/3 | 3/3 |
| (3,8) | netA(3cmp) | 255 | 3 | 12 | 0 | 16 | 6 | 10 / 15 | 93 | 3 | 7 | 3/3 | 3/3 |
| (3,8) | netA(3cmp) | 255 | 4 | 12 | 0 | 16 | 6 | 10 / 15 | 78 | 3 | 7 | 3/3 | 3/3 |
| (3,8) | netA(3cmp) | 255 | 5 | 12 | 0 | 16 | 6 | 10 / 15 | 63 | 3 | 7 | 3/3 | 3/3 |
| (3,8) | netA(3cmp) | 255 | 6 | 12 | 0 | 16 | 6 | 12 / 16 | 48 | 3 | 8 | 3/3 | 3/3 |
| (3,8) | netA(3cmp) | 255 | 7 | 10 | 2 | 14 | 9 | 10 / 14 | 30 | 3 | 15 | 3/3 | 3/3 |
| (3,8) | netB(3cmp) | 255 | 0 | 6 | 2 | 10 | 10 | 6 / 10 | 134 | 3 | 7 | 3/3 | 3/3 |
| (3,8) | netB(3cmp) | 255 | 1 | 6 | 0 | 11 | 4 | 6 / 11 | 123 | 3 | 8 | 3/3 | 3/3 |
| (3,8) | netB(3cmp) | 255 | 2 | 6 | 0 | 11 | 4 | 6 / 11 | 109 | 3 | 8 | 3/3 | 3/3 |
| (3,8) | netB(3cmp) | 255 | 3 | 6 | 0 | 11 | 4 | 6 / 11 | 95 | 3 | 8 | 3/3 | 3/3 |
| (3,8) | netB(3cmp) | 255 | 4 | 6 | 0 | 11 | 4 | 6 / 11 | 81 | 3 | 8 | 3/3 | 3/3 |
| (3,8) | netB(3cmp) | 255 | 5 | 6 | 0 | 11 | 4 | 6 / 11 | 67 | 3 | 8 | 3/3 | 3/3 |
| (3,8) | netB(3cmp) | 255 | 6 | 6 | 0 | 11 | 4 | 6 / 11 | 53 | 3 | 10 | 3/3 | 3/3 |
| (3,8) | netB(3cmp) | 255 | 7 | 5 | 1 | 11 | 5 | 5 / 11 | 36 | 3 | 33 | 3/3 | 3/3 |
| (3,8) | bucket_best | 11227 | 0 | 383 | 1386 | 1786 | 1672 | 383 / 1786 | 2757 | 3 | 504 | 3/3 | 3/3 |
| (3,8) | bucket_best | 11227 | 1 | 323 | 810 | 890 | 840 | 323 / 890 | 1863 | 7 | 253 | 3/3 | 3/3 |
| (3,8) | bucket_best | 11227 | 2 | 237 | 458 | 442 | 422 | 237 / 442 | 1413 | 15 | 134 | 3/3 | 3/3 |
| (3,8) | bucket_best | 11227 | 3 | 179 | 250 | 218 | 212 | 179 / 218 | 1179 | 31 | 87 | 3/3 | 3/3 |
| (3,8) | bucket_best | 11227 | 4 | 169 | 130 | 106 | 106 | 169 / 106 | 1041 | 63 | 88 | 3/3 | 3/3 |
| (3,8) | bucket_best | 11227 | 5 | 227 | 62 | 50 | 52 | 227 / 50 | 927 | 127 | 137 | 3/3 | 3/3 |
| (3,8) | bucket_best | 11227 | 6 | 395 | 24 | 22 | 24 | 395 / 22 | 777 | 255 | 258 | 3/3 | 3/3 |
| (3,8) | bucket_best | 11227 | 7 | 764 | 3 | 7 | 9 | 764 / 7 | 513 | 511 | 511 | 3/3 | 3/3 |
| (3,8) | bucket_fa | 12368 | 0 | 640 | 1131 | 1785 | 1657 | 640 / 1785 | 3522 | 5 | 506 | 3/3 | 3/3 |
| (3,8) | bucket_fa | 12368 | 1 | 452 | 683 | 889 | 890 | 452 / 825 | 2244 | 9 | 255 | 3/3 | 3/3 |
| (3,8) | bucket_fa | 12368 | 2 | 302 | 395 | 441 | 442 | 302 / 409 | 1602 | 17 | 136 | 3/3 | 3/3 |
| (3,8) | bucket_fa | 12368 | 3 | 212 | 219 | 217 | 218 | 212 / 201 | 1272 | 33 | 89 | 3/3 | 3/3 |
| (3,8) | bucket_fa | 12368 | 4 | 186 | 115 | 105 | 106 | 186 / 97 | 1086 | 65 | 90 | 3/3 | 3/3 |
| (3,8) | bucket_fa | 12368 | 5 | 236 | 55 | 49 | 50 | 236 / 45 | 948 | 129 | 139 | 3/3 | 3/3 |
| (3,8) | bucket_fa | 12368 | 6 | 400 | 21 | 21 | 22 | 400 / 19 | 786 | 257 | 260 | 3/3 | 3/3 |
| (3,8) | bucket_fa | 12368 | 7 | 767 | 2 | 7 | 8 | 767 / 6 | 516 | 513 | 513 | 3/3 | 3/3 |
| (4,8) | netA(5cmp) | 425 | 0 | 12 | 2 | 13 | 10 | 10 / 11 | 300 | 4 | 7 | 4/4 | 4/4 |
| (4,8) | netA(5cmp) | 425 | 1 | 12 | 0 | 17 | 4 | 10 / 15 | 276 | 4 | 8 | 4/4 | 4/4 |
| (4,8) | netA(5cmp) | 425 | 2 | 12 | 0 | 17 | 4 | 10 / 15 | 244 | 4 | 8 | 4/4 | 4/4 |
| (4,8) | netA(5cmp) | 425 | 3 | 12 | 0 | 17 | 4 | 10 / 15 | 212 | 4 | 8 | 4/4 | 4/4 |
| (4,8) | netA(5cmp) | 425 | 4 | 12 | 0 | 17 | 4 | 10 / 15 | 180 | 4 | 8 | 4/4 | 4/4 |
| (4,8) | netA(5cmp) | 425 | 5 | 12 | 0 | 17 | 4 | 10 / 15 | 148 | 4 | 9 | 4/4 | 4/4 |
| (4,8) | netA(5cmp) | 425 | 6 | 12 | 0 | 17 | 4 | 12 / 17 | 116 | 4 | 10 | 4/4 | 4/4 |
| (4,8) | netA(5cmp) | 425 | 7 | 10 | 1 | 15 | 6 | 10 / 15 | 81 | 4 | 26 | 4/4 | 4/4 |
| (4,8) | netB(6cmp) | 510 | 0 | 18 | 1 | 18 | 13 | 15 / 16 | 217 | 4 | 7 | 4/4 | 4/4 |
| (4,8) | netB(6cmp) | 510 | 1 | 18 | 0 | 24 | 8 | 15 / 22 | 198 | 4 | 8 | 4/4 | 4/4 |
| (4,8) | netB(6cmp) | 510 | 2 | 18 | 0 | 24 | 8 | 15 / 22 | 173 | 4 | 8 | 4/4 | 4/4 |
| (4,8) | netB(6cmp) | 510 | 3 | 18 | 0 | 24 | 8 | 15 / 22 | 148 | 4 | 8 | 4/4 | 4/4 |
| (4,8) | netB(6cmp) | 510 | 4 | 18 | 0 | 24 | 8 | 15 / 22 | 123 | 4 | 8 | 4/4 | 4/4 |
| (4,8) | netB(6cmp) | 510 | 5 | 18 | 0 | 24 | 8 | 15 / 22 | 98 | 4 | 8 | 4/4 | 4/4 |
| (4,8) | netB(6cmp) | 510 | 6 | 18 | 0 | 24 | 8 | 18 / 24 | 73 | 4 | 9 | 4/4 | 4/4 |
| (4,8) | netB(6cmp) | 510 | 7 | 15 | 3 | 21 | 13 | 15 / 21 | 45 | 4 | 16 | 4/4 | 4/4 |
| (4,8) | bucket_best | 15984 | 0 | 639 | 1386 | 1913 | 1912 | 639 / 1913 | 4271 | 4 | 505 | 4/4 | 4/4 |
| (4,8) | bucket_best | 15984 | 1 | 451 | 810 | 953 | 954 | 451 / 953 | 2865 | 10 | 256 | 4/4 | 4/4 |
| (4,8) | bucket_best | 15984 | 2 | 301 | 458 | 473 | 474 | 301 / 473 | 2157 | 22 | 141 | 4/4 | 4/4 |
| (4,8) | bucket_best | 15984 | 3 | 211 | 250 | 233 | 234 | 211 / 233 | 1789 | 46 | 102 | 4/4 | 4/4 |
| (4,8) | bucket_best | 15984 | 4 | 185 | 130 | 113 | 114 | 185 / 113 | 1573 | 94 | 119 | 4/4 | 4/4 |
| (4,8) | bucket_best | 15984 | 5 | 235 | 62 | 53 | 54 | 235 / 53 | 1397 | 190 | 200 | 4/4 | 4/4 |
| (4,8) | bucket_best | 15984 | 6 | 399 | 24 | 23 | 24 | 399 / 23 | 1169 | 382 | 385 | 4/4 | 4/4 |
| (4,8) | bucket_best | 15984 | 7 | 766 | 3 | 8 | 9 | 766 / 8 | 771 | 766 | 766 | 4/4 | 4/4 |
| (4,8) | bucket_fa | 17890 | 0 | 768 | 1131 | 2296 | 1912 | 640 / 1785 | 4653 | 4 | 505 | 4/4 | 4/4 |
| (4,8) | bucket_fa | 17890 | 1 | 516 | 683 | 1081 | 1017 | 452 / 889 | 2992 | 10 | 256 | 4/4 | 4/4 |
| (4,8) | bucket_fa | 17890 | 2 | 334 | 395 | 537 | 505 | 302 / 441 | 2220 | 22 | 141 | 4/4 | 4/4 |
| (4,8) | bucket_fa | 17890 | 3 | 228 | 219 | 265 | 249 | 212 / 217 | 1820 | 46 | 102 | 4/4 | 4/4 |
| (4,8) | bucket_fa | 17890 | 4 | 194 | 115 | 129 | 121 | 186 / 105 | 1588 | 94 | 119 | 4/4 | 4/4 |
| (4,8) | bucket_fa | 17890 | 5 | 240 | 55 | 61 | 57 | 236 / 49 | 1404 | 190 | 200 | 4/4 | 4/4 |
| (4,8) | bucket_fa | 17890 | 6 | 402 | 21 | 27 | 25 | 400 / 21 | 1172 | 382 | 385 | 4/4 | 4/4 |
| (4,8) | bucket_fa | 17890 | 7 | 768 | 2 | 9 | 9 | 767 / 6 | 772 | 766 | 766 | 4/4 | 4/4 |
| (5,8) | netA(9cmp) | 765 | 0 | 18 | 3 | 23 | 15 | 15 / 16 | 632 | 5 | 9 | 5/5 | 5/5 |
| (5,8) | netA(9cmp) | 765 | 1 | 18 | 0 | 28 | 4 | 15 / 22 | 578 | 5 | 9 | 5/5 | 5/5 |
| (5,8) | netA(9cmp) | 765 | 2 | 18 | 0 | 28 | 4 | 15 / 22 | 509 | 5 | 9 | 5/5 | 5/5 |
| (5,8) | netA(9cmp) | 765 | 3 | 18 | 0 | 28 | 4 | 15 / 22 | 440 | 5 | 9 | 5/5 | 5/5 |
| (5,8) | netA(9cmp) | 765 | 4 | 18 | 0 | 28 | 4 | 15 / 22 | 371 | 5 | 10 | 5/5 | 5/5 |
| (5,8) | netA(9cmp) | 765 | 5 | 18 | 0 | 28 | 4 | 15 / 22 | 302 | 5 | 9 | 5/5 | 5/5 |
| (5,8) | netA(9cmp) | 765 | 6 | 18 | 0 | 28 | 4 | 18 / 27 | 233 | 5 | 12 | 5/5 | 5/5 |
| (5,8) | netA(9cmp) | 765 | 7 | 15 | 1 | 25 | 6 | 15 / 25 | 159 | 5 | 40 | 5/5 | 5/5 |
| (5,8) | netB(9cmp) | 765 | 0 | 17 | 3 | 18 | 15 | 14 / 15 | 549 | 5 | 8 | 5/5 | 5/5 |
| (5,8) | netB(9cmp) | 765 | 1 | 17 | 0 | 24 | 4 | 13 / 19 | 506 | 5 | 9 | 5/5 | 5/5 |
| (5,8) | netB(9cmp) | 765 | 2 | 17 | 0 | 24 | 4 | 13 / 19 | 449 | 5 | 9 | 5/5 | 5/5 |
| (5,8) | netB(9cmp) | 765 | 3 | 17 | 0 | 24 | 4 | 13 / 19 | 392 | 5 | 9 | 5/5 | 5/5 |
| (5,8) | netB(9cmp) | 765 | 4 | 17 | 0 | 24 | 4 | 13 / 19 | 335 | 5 | 10 | 5/5 | 5/5 |
| (5,8) | netB(9cmp) | 765 | 5 | 17 | 0 | 24 | 4 | 13 / 19 | 278 | 5 | 9 | 5/5 | 5/5 |
| (5,8) | netB(9cmp) | 765 | 6 | 18 | 0 | 26 | 4 | 15 / 23 | 221 | 5 | 11 | 5/5 | 5/5 |
| (5,8) | netB(9cmp) | 765 | 7 | 29 | 1 | 41 | 6 | 26 / 36 | 157 | 5 | 42 | 5/5 | 5/5 |
| (5,8) | bucket_best | 22782 | 0 | 640 | 1131 | 1658 | 1529 | 640 / 1657 | 5530 | 5 | 506 | 5/5 | 5/5 |
| (5,8) | bucket_best | 22782 | 1 | 452 | 683 | 889 | 826 | 452 / 825 | 3740 | 13 | 259 | 5/5 | 5/5 |
| (5,8) | bucket_best | 22782 | 2 | 302 | 395 | 441 | 410 | 302 / 409 | 2838 | 29 | 148 | 5/5 | 5/5 |
| (5,8) | bucket_best | 22782 | 3 | 212 | 219 | 217 | 202 | 212 / 201 | 2368 | 61 | 117 | 5/5 | 5/5 |
| (5,8) | bucket_best | 22782 | 4 | 186 | 115 | 105 | 98 | 186 / 97 | 2090 | 125 | 150 | 5/5 | 5/5 |
| (5,8) | bucket_best | 22782 | 5 | 236 | 55 | 49 | 46 | 236 / 45 | 1860 | 253 | 263 | 5/5 | 5/5 |
| (5,8) | bucket_best | 22782 | 6 | 400 | 21 | 21 | 20 | 400 / 19 | 1558 | 509 | 512 | 5/5 | 5/5 |
| (5,8) | bucket_best | 22782 | 7 | 767 | 2 | 7 | 7 | 767 / 6 | 1028 | 1021 | 1021 | 5/5 | 5/5 |
| (5,8) | bucket_fa | 22782 | 0 | 640 | 1131 | 1658 | 1529 | 640 / 1657 | 5530 | 5 | 506 | 5/5 | 5/5 |
| (5,8) | bucket_fa | 22782 | 1 | 452 | 683 | 889 | 826 | 452 / 825 | 3740 | 13 | 259 | 5/5 | 5/5 |
| (5,8) | bucket_fa | 22782 | 2 | 302 | 395 | 441 | 410 | 302 / 409 | 2838 | 29 | 148 | 5/5 | 5/5 |
| (5,8) | bucket_fa | 22782 | 3 | 212 | 219 | 217 | 202 | 212 / 201 | 2368 | 61 | 117 | 5/5 | 5/5 |
| (5,8) | bucket_fa | 22782 | 4 | 186 | 115 | 105 | 98 | 186 / 97 | 2090 | 125 | 150 | 5/5 | 5/5 |
| (5,8) | bucket_fa | 22782 | 5 | 236 | 55 | 49 | 46 | 236 / 45 | 1860 | 253 | 263 | 5/5 | 5/5 |
| (5,8) | bucket_fa | 22782 | 6 | 400 | 21 | 21 | 20 | 400 / 19 | 1558 | 509 | 512 | 5/5 | 5/5 |
| (5,8) | bucket_fa | 22782 | 7 | 767 | 2 | 7 | 7 | 767 / 6 | 1028 | 1021 | 1021 | 5/5 | 5/5 |

## Summary (all keys, all bits)

| cell | circuit | size | min strict (both sides) | min merge x:=0 | mean strict0 | mean strict1 | mean merge0 | mean merge1 | mean S' | min S' | max S' | mean S'' | mean S |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| (3,4) | netA(3cmp) | 123 | 0 | 11 | 12.5 | 0.7 | 16.7 | 6.8 | 3.3 | 3 | 5 | 9.3 | 64.7 |
| (3,4) | netB(3cmp) | 123 | 0 | 10 | 10.6 | 0.7 | 16.1 | 6.2 | 3.0 | 3 | 3 | 10.7 | 65.2 |
| (3,4) | bucket_best | 551 | 3 | 7 | 34.2 | 32.9 | 48.1 | 48.8 | 13.9 | 3 | 31 | 24.1 | 87.9 |
| (3,4) | bucket_fa | 616 | 2 | 6 | 37.8 | 26.4 | 44.8 | 44.7 | 14.6 | 3 | 32 | 24.1 | 116.7 |
| (3,5) | netA(3cmp) | 156 | 0 | 11 | 12.6 | 0.5 | 17.1 | 6.4 | 3.3 | 3 | 5 | 9.5 | 80.0 |
| (3,5) | netB(3cmp) | 156 | 0 | 10 | 10.7 | 0.5 | 16.4 | 5.8 | 3.0 | 3 | 3 | 10.6 | 80.7 |
| (3,5) | bucket_best | 1240 | 3 | 7 | 63.4 | 62.7 | 84.1 | 82.9 | 23.7 | 3 | 63 | 43.2 | 179.9 |
| (3,5) | bucket_fa | 1376 | 2 | 6 | 68.7 | 51.3 | 79.3 | 77.7 | 24.4 | 3 | 64 | 43.2 | 230.9 |
| (3,8) | netA(3cmp) | 255 | 0 | 11 | 12.8 | 0.3 | 17.7 | 5.9 | 3.2 | 3 | 5 | 10.2 | 125.0 |
| (3,8) | netB(3cmp) | 255 | 0 | 10 | 10.8 | 0.3 | 16.9 | 5.2 | 3.0 | 3 | 3 | 10.5 | 126.0 |
| (3,8) | bucket_best | 11227 | 3 | 7 | 377.1 | 390.4 | 460.8 | 435.4 | 126.5 | 3 | 511 | 247.2 | 1392.4 |
| (3,8) | bucket_fa | 12368 | 2 | 6 | 399.4 | 327.6 | 439.2 | 424.2 | 127.2 | 3 | 513 | 247.2 | 1674.9 |
| (4,8) | netA(5cmp) | 425 | 0 | 11 | 12.8 | 0.3 | 18.0 | 5.4 | 4.1 | 4 | 6 | 10.4 | 198.8 |
| (4,8) | netB(6cmp) | 510 | 0 | 16 | 19.1 | 0.5 | 26.0 | 7.3 | 4.2 | 4 | 8 | 13.9 | 251.7 |
| (4,8) | bucket_best | 15984 | 3 | 8 | 398.4 | 390.4 | 471.1 | 471.9 | 189.2 | 4 | 766 | 309.2 | 1999.0 |
| (4,8) | bucket_fa | 17890 | 2 | 6 | 407.3 | 327.6 | 475.0 | 408.0 | 189.2 | 4 | 766 | 309.2 | 2446.4 |
| (5,8) | netA(9cmp) | 765 | 0 | 16 | 19.2 | 0.3 | 28.4 | 6.3 | 5.1 | 5 | 7 | 13.3 | 357.2 |
| (5,8) | netB(9cmp) | 765 | 0 | 15 | 18.7 | 0.5 | 26.5 | 6.1 | 5.0 | 5 | 5 | 14.7 | 375.2 |
| (5,8) | bucket_best | 22782 | 2 | 6 | 399.4 | 327.6 | 420.1 | 385.9 | 252.0 | 5 | 1021 | 372.0 | 3135.0 |
| (5,8) | bucket_fa | 22782 | 2 | 6 | 399.4 | 327.6 | 420.1 | 385.9 | 252.0 | 5 | 1021 | 372.0 | 3135.0 |

Free context (single bit x:=c, no prefix zeroed) is in the json as `free_*`.

## Findings
- Network circuits (11w-3 comparator): strict x:=0 loss per bit is about 11-19 gates (mean 11-19), x:=1 strict loss is about 0-2 (min 0 at many positions); with merges the x:=0 loss is >= 10 in every cell. Loss grows slowly with the comparator count (n=3: ~11, n=4/5: 11-19), not with w.
- Bucket circuits: strict loss per bit >= 2-3 for every key/bit/side, but means grow with w (they are far larger circuits), at fixed w=8 roughly flat in n (377-407 strict0).
- S' (pure steering gates): networks have exactly n (one exact selector per rank, i.e. the output gates) to n+2; the n selectors [m=r] are realised in every case (sel column = n). Bucket circuits realise many extra copies (S' mean 126-252 at w=8, growing with n).
- (5,8) bucket_best and bucket_fa are the same gate list (the variant choice coincides at n=5).
- Caveat: (4,8),(5,8) measurements are sampled (2^16 inputs), evidence only; (3,4),(3,5) exact; (3,8) verification exact (2^24) but measurement sampled.
