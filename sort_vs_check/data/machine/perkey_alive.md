# Per-key alive gates at w ≥ log2 n

Base assignment: the n keys take n distinct evenly spaced values (m·(2^w−1)/(n−1)); for each key i, all other keys stay at their base values and key i ranges over all 2^w values (so it can land in any position). A_i = gates whose restricted function of key i is non-constant and not a literal ±(bit of key i). Joint fraction = |A_i ∩ A_j| / |A_i| (avg over ordered pairs; 'adjacent' = j = i+1). Families: Batcher / insertion networks (7w−4 comparator; box at w=2), rank-and-route, bucket. Exact (2^w rows). Script perkey.py, data perkey.json. Note: this is the single-free-key variant with all other keys at their base values (the pair variant is approximated by intersecting single-key alive sets at the same base).

| n | w | family | size | min_i |A_i| | min/(w·log2 n) | avg/(w·log2 n) | joint avg | joint adjacent | Σ_i |A_i| / size |
|---|---|---|---|---|---|---|---|---|---|
| 4 | 2 | batcher | 45 | 3 | 0.75 | 1.81 | 0.329 | 0.378 | 0.64 |
| 4 | 2 | insertion | 54 | 9 | 2.25 | 3.5 | 0.568 | 0.621 | 1.04 |
| 4 | 2 | rank_route | 140 | 22 | 5.5 | 6.19 | 0.442 | 0.574 | 0.71 |
| 4 | 2 | bucket | 46 | 10 | 2.5 | 2.62 | 0.298 | 0.436 | 0.91 |
| 4 | 4 | batcher | 120 | 19 | 2.38 | 4.5 | 0.576 | 0.657 | 1.2 |
| 4 | 4 | insertion | 144 | 45 | 5.62 | 7.47 | 0.622 | 0.653 | 1.66 |
| 4 | 4 | rank_route | 244 | 46 | 5.75 | 7.62 | 0.468 | 0.567 | 1.0 |
| 4 | 4 | bucket | 326 | 94 | 11.75 | 12.62 | 0.394 | 0.511 | 1.24 |
| 8 | 3 | batcher | 323 | 67 | 7.44 | 8.93 | 0.532 | 0.814 | 1.99 |
| 8 | 3 | insertion | 476 | 68 | 7.56 | 15.85 | 0.578 | 0.709 | 2.4 |
| 8 | 3 | rank_route | 936 | 149 | 16.56 | 20.1 | 0.5 | 0.633 | 1.55 |
| 8 | 3 | bucket | 366 | 59 | 6.56 | 11.03 | 0.672 | 0.782 | 2.17 |
| 8 | 6 | batcher | 722 | 234 | 13.0 | 14.58 | 0.635 | 0.845 | 2.91 |
| 8 | 6 | insertion | 1064 | 192 | 10.67 | 26.85 | 0.694 | 0.766 | 3.63 |
| 8 | 6 | rank_route | 1632 | 315 | 17.5 | 21.04 | 0.542 | 0.635 | 1.86 |
| 8 | 6 | bucket | 3966 | 846 | 47.0 | 68.91 | 0.711 | 0.797 | 2.5 |
| 16 | 4 | batcher | 1512 | 282 | 17.62 | 19.96 | 0.52 | 0.878 | 3.38 |
| 16 | 4 | insertion | 2880 | 224 | 14.0 | 50.2 | 0.595 | 0.789 | 4.46 |
| 16 | 4 | rank_route | 5168 | 663 | 41.44 | 51.32 | 0.562 | 0.726 | 2.54 |
| 16 | 4 | bucket | 1994 | 258 | 16.12 | 29.98 | 0.723 | 0.874 | 3.85 |
| 16 | 8 | batcher | 3276 | 1022 | 31.94 | 33.34 | 0.619 | 0.906 | 5.21 |
| 16 | 8 | insertion | 6240 | 597 | 18.66 | 85.79 | 0.713 | 0.838 | 7.04 |
| 16 | 8 | rank_route | 9072 | 1313 | 41.03 | 53.46 | 0.596 | 0.718 | 3.02 |
| 16 | 8 | bucket | 37738 | 6294 | 196.69 | 319.45 | 0.77 | 0.888 | 4.33 |
| 32 | 5 | batcher | 5921 | 902 | 36.08 | 39.42 | 0.505 | 0.92 | 5.33 |
| 32 | 5 | insertion | 15376 | 628 | 25.12 | 156.04 | 0.602 | 0.853 | 8.12 |
| 32 | 5 | rank_route | 25888 | 2604 | 104.16 | 133.65 | 0.609 | 0.81 | 4.13 |
| 32 | 5 | bucket | 9342 | 1045 | 41.8 | 81.46 | 0.759 | 0.932 | 6.98 |

## Reading

- Smallest per-key alive count over all families, divided by w·log2 n: (4,2) 0.75 [batcher], (4,4) 2.38 [batcher], (8,3) 6.56 [bucket], (8,6) 10.67 [insertion], (16,4) 14.0 [insertion], (16,8) 18.66 [insertion], (32,5) 25.12 [insertion].
- Every family shows ≥ c·w·log2 n alive gates for every key, and c GROWS with n (min ≈ 0.75 at n = 4, ≈ 6.6 at n = 8, ≈ 14 at n = 16, ≈ 25 at n = 32 at w = log2 n): with the other keys fixed, one free key still influences a large part of the circuit (its possible paths through the network, or all 2^w − 1 thresholds of the bucket counts). Bucket/counting circuits are no exception: per key ≥ 6.6·w·log2 n at n = 8 and ≥ 16·w·log2 n at n = 16.
- Joint work is large: |A_i ∩ A_j| / |A_i| ≈ 0.3–0.77 on average and 0.38–0.93 for adjacent keys, and Σ_i |A_i| / size ≈ 0.6–8 — the alive sets overlap heavily, so "gates of its own" per key (A_i minus the others' sets) is much smaller than |A_i|. The per-key alive count therefore does not by itself give a lower bound of n·κ·w·log n on size; a proof would need to bound the overlap (the "joint work saves at most a constant factor" part), which the data does not support as a constant: the overlap fraction rises with n (adjacent: 0.38 → 0.92 for Batcher from n = 4 to 32).
- Caveat: constructions only; alive counts depend on the base assignment.
