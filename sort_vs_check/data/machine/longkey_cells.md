# Long-key cells and stress test of LongKeySortBound 2 1 4

All sorters verified (exhaustive n·w ≤ 16, else random+structured). Checker = (n−1)(4w−3)+(n−2) = 4nw − 4w − 2n + 1 (ripple; CheckerTwo at w=2 is lower). Proved sorter lower bound lb = 2nw + n − 3 (n ≥ 3), 4w − 1 (n = 2), max(·, 7w − 1) at n = 3. Best-known-COMP(n) column = (best known comparator count)·(7w − 4), formula only (only Batcher networks are built/verified). Data longkey.json (script longkey.py).

## (A) Long-key cells

| n | w | best verified | size | checker | sorter/checker | lb | lb − checker | best-known-COMP formula |
|---|---|---|---|---|---|---|---|---|
| 2 | 3 | batcher | 17 | 9 | 1.89 | 11 | 2 | 17 |
| 2 | 8 | batcher | 52 | 29 | 1.79 | 31 | 2 | 52 |
| 3 | 8 | batcher | 156 | 59 | 2.64 | 55 | -4 | 156 |
| 4 | 8 | batcher | 260 | 89 | 2.92 | 65 | -24 | 260 |
| 8 | 8 | batcher | 988 | 209 | 4.73 | 133 | -76 | 988 |
| 16 | 8 | batcher | 3276 | 449 | 7.3 | 269 | -180 | 3120 |
| 64 | 3 | bucket | 3922 | 629 | 6.24 | 445 | -184 | – |
| 64 | 8 | batcher | 28236 | 1889 | 14.95 | 1085 | -804 | – |
| 5 | 8 | batcher | 468 | 119 | 3.93 | 82 | -37 | 468 |
| 6 | 8 | batcher | 624 | 149 | 4.19 | 99 | -50 | 624 |
| 7 | 8 | batcher | 832 | 179 | 4.65 | 116 | -63 | 832 |
| 9 | 8 | batcher | 1456 | 239 | 6.09 | 150 | -89 | 1300 |
| 10 | 8 | batcher | 1664 | 269 | 6.19 | 167 | -102 | 1508 |
| 11 | 8 | batcher | 1976 | 299 | 6.61 | 184 | -115 | 1820 |
| 12 | 8 | batcher | 2184 | 329 | 6.64 | 201 | -128 | 2028 |
| 13 | 8 | batcher | 2496 | 359 | 6.95 | 218 | -141 | 2340 |
| 14 | 8 | batcher | 2756 | 389 | 7.08 | 235 | -154 | 2652 |
| 15 | 8 | batcher | 3068 | 419 | 7.32 | 252 | -167 | 2912 |

Why the sorter costs more: with w ≥ log2 n the best sorter is a comparator network; it uses C(n) comparators (C = 1, 3, 5, 9, 12, 16, 19, … best known; Batcher ≈ n·log2²n/4) at 7w − 4 gates each, against the checker's n − 1 comparisons at 4w − 3 each plus n − 2 ANDs. Sorter/checker ≈ C(n)(7w − 4)/((n−1)(4w−2)) → (7/4)·C(n)/(n−1): 1.75 per comparator × (C(n)/(n−1)) comparators per checked pair (1, 1.5, 1.67, 2.25, 2.4, 2.67, 2.71 … for n = 2..8, growing like log² n for Batcher). Bucket helps only at small w (64,3). The proved lower bound lb is BELOW the checker in every long-key cell (margin −4 at (3,8), −24 at (4,8), … −804 at (64,8)): no separation is proved there; the constructions sit 2.6–15× above the checker.

## (B) Stress test: every B2 sorter of n ≥ 4 keys of w ≥ ⌊log2 n⌋ bits has ≥ 2·n·w·⌊log2 n⌋ gates?

| n | w | best | size | bound 2nwL | coef size/(nwL) | size/(nw) | best-known-COMP coef |
|---|---|---|---|---|---|---|---|
| 4 | 2 | batcher | 45 | 32 | 2.812 | 5.62 | 3.125 |
| 4 | 3 | batcher | 85 | 48 | 3.542 | 7.08 | 3.542 |
| 4 | 4 | batcher | 120 | 64 | 3.75 | 7.5 | 3.75 |
| 5 | 2 | bucket | 68 | 40 | 3.4 | 6.8 | 4.5 |
| 5 | 3 | batcher | 153 | 60 | 5.1 | 10.2 | 5.1 |
| 5 | 4 | batcher | 216 | 80 | 5.4 | 10.8 | 5.4 |
| 6 | 2 | bucket | 90 | 48 | 3.75 | 7.5 | 5.0 |
| 6 | 3 | batcher | 204 | 72 | 5.667 | 11.33 | 5.667 |
| 6 | 4 | batcher | 288 | 96 | 6.0 | 12.0 | 6.0 |
| 8 | 3 | batcher | 323 | 144 | 4.486 | 13.46 | 4.486 |
| 8 | 4 | batcher | 456 | 192 | 4.75 | 14.25 | 4.75 |
| 8 | 6 | batcher | 722 | 288 | 5.014 | 15.04 | 5.014 |
| 12 | 3 | bucket | 612 | 216 | 5.667 | 17.0 | 6.139 |
| 12 | 4 | batcher | 1008 | 288 | 7.0 | 21.0 | 6.5 |
| 12 | 6 | batcher | 1596 | 432 | 7.389 | 22.17 | 6.861 |
| 16 | 4 | batcher | 1512 | 512 | 5.906 | 23.62 | 5.625 |
| 16 | 5 | batcher | 1953 | 640 | 6.103 | 24.41 | 5.812 |
| 16 | 8 | batcher | 3276 | 1024 | 6.398 | 25.59 | 6.094 |
| 32 | 5 | batcher | 5921 | 1600 | 7.401 | 37.01 | – |
| 32 | 6 | batcher | 7258 | 1920 | 7.56 | 37.8 | – |
| 32 | 10 | batcher | 12606 | 3200 | 7.879 | 39.39 | – |
| 64 | 6 | batcher | 20634 | 4608 | 8.956 | 53.73 | – |
| 64 | 7 | batcher | 24435 | 5376 | 9.09 | 54.54 | – |
| 64 | 12 | batcher | 43440 | 9216 | 9.427 | 56.56 | – |

- NOT refuted: the smallest coefficient size/(n·w·⌊log2 n⌋) over everything built is 2.81 at (4,2) (stored minimum unchanged); 3.4 at (5,2) (bucket); ≥ 4.49 for n ≥ 8; the best-known-COMP formula gives at best 3.125 at (4,2).
- Growth in n at w ≈ log2 n: coefficient 2.8–3.75 (n=4), 4.5–5.0 (n=8), 5.9–6.4 (n=16), 7.4–7.9 (n=32), 9.0–9.4 (n=64); size/(n·w): 5.6–7.5 (n=4) → 54–57 (n=64). The constructions grow like log² n (Batcher), so nothing we build gets close to the conjectured 2·n·w·log n; the hypothesis is far from tested at the top end.
- Hybrids not better here: bucket on the top bits costs ≈ 11·2^w per key (bucket.md), which at w ≈ log2 n is ≈ 11n per key; LSD radix with a stable 1-bit partition needs routing of w-bit records per pass (selector routing ≈ n²w, Beneš ≈ n·w·log n per pass), giving ≥ c·n·w²·log n — worse than networks at these sizes (tricks.md: radix ≥ 4× Batcher at n = 16). A c < 2 construction would need sub-network-cost routing; none found.
