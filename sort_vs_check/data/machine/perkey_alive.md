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

## Exclusive counts and charging (min over 5 bases: spread, clustered, reversed spread, 2 random)

E_i = gates alive for key i and dead (constant or literal) for every other single free key at the same base. charge_i = Σ_{g ∈ A_i} 1/#{j : g ∈ A_j}. Each column is the MINIMUM over the 5 bases (base named). Script perkey2.py, data perkey2.json.

| n | w | family | size | Σ|E_i| / (n·w·log2 n) | Σ|E_i| / size | min_i charge_i / (w·log2 n) |
|---|---|---|---|---|---|---|
| 4 | 2 | batcher | 45 | 0.625 (random0) | 0.222 (random0) | 0.25 (random0) |
| 4 | 2 | insertion | 54 | 0.438 (random1) | 0.13 (random1) | 0.5 (random0) |
| 4 | 2 | rank_route | 140 | 1.875 (spread) | 0.214 (spread) | 2.125 (spread) |
| 4 | 2 | bucket | 46 | 0.75 (random1) | 0.261 (random1) | 1.25 (random1) |
| 4 | 4 | batcher | 120 | 0.312 (clustered) | 0.083 (clustered) | 0.74 (reversed_spread) |
| 4 | 4 | insertion | 144 | 0.469 (clustered) | 0.104 (clustered) | 1.656 (clustered) |
| 4 | 4 | rank_route | 244 | 2.0 (clustered) | 0.262 (clustered) | 2.375 (spread) |
| 4 | 4 | bucket | 326 | 3.469 (clustered) | 0.34 (clustered) | 5.781 (random1) |
| 8 | 3 | batcher | 323 | 0.319 (reversed_spread) | 0.071 (reversed_spread) | 1.268 (random0) |
| 8 | 3 | insertion | 476 | 1.028 (spread) | 0.155 (spread) | 2.16 (random0) |
| 8 | 3 | rank_route | 936 | 3.361 (random1) | 0.259 (random1) | 5.215 (random0) |
| 8 | 3 | bucket | 366 | 1.028 (spread) | 0.202 (spread) | 1.604 (random0) |
| 8 | 6 | batcher | 722 | 0.132 (clustered) | 0.026 (clustered) | 1.796 (clustered) |
| 8 | 6 | insertion | 1064 | 0.438 (clustered) | 0.059 (clustered) | 2.377 (clustered) |
| 8 | 6 | rank_route | 1632 | 2.715 (clustered) | 0.24 (clustered) | 4.759 (clustered) |
| 8 | 6 | bucket | 3966 | 6.792 (clustered) | 0.247 (clustered) | 12.056 (random0) |
| 16 | 4 | batcher | 1512 | 0.168 (reversed_spread) | 0.028 (reversed_spread) | 2.463 (random0) |
| 16 | 4 | insertion | 2880 | 1.695 (spread) | 0.151 (spread) | 4.991 (spread) |
| 16 | 4 | rank_route | 5168 | 5.648 (random1) | 0.28 (random1) | 10.515 (spread) |
| 16 | 4 | bucket | 1994 | 1.469 (spread) | 0.189 (spread) | 2.756 (random0) |
| 16 | 8 | batcher | 3276 | 0.07 (clustered) | 0.011 (clustered) | 2.197 (clustered) |
| 16 | 8 | insertion | 6240 | 0.832 (clustered) | 0.068 (clustered) | 3.678 (clustered) |
| 16 | 8 | rank_route | 9072 | 3.818 (clustered) | 0.215 (clustered) | 8.252 (clustered) |
| 16 | 8 | bucket | 37738 | 15.953 (clustered) | 0.216 (clustered) | 29.609 (random1) |
| 32 | 5 | batcher | 5921 | 0.1 (reversed_spread) | 0.014 (reversed_spread) | 3.18 (random1) |
| 32 | 5 | insertion | 15376 | 3.328 (spread) | 0.173 (spread) | 8.386 (spread) |
| 32 | 5 | rank_route | 25888 | 8.849 (random1) | 0.273 (random1) | 16.449 (random0) |
| 32 | 5 | bucket | 9342 | 2.141 (spread) | 0.183 (spread) | 3.823 (random1) |

Minimum over families: (4,2) exclusive 0.438, charge 0.25; (4,4) exclusive 0.312, charge 0.74; (8,3) exclusive 0.319, charge 1.268; (8,6) exclusive 0.132, charge 1.796; (16,4) exclusive 0.168, charge 2.463; (16,8) exclusive 0.07, charge 2.197; (32,5) exclusive 0.1, charge 3.18.

### Reading

- EXCLUSIVE count FALLS with n: Σ_i|E_i|/(n·w·log2 n) for Batcher at w = log2 n is 0.63, 0.32, 0.17, 0.10 (n = 4, 8, 16, 32), and Σ|E_i|/size 0.22, 0.07, 0.03, 0.014. Most alive gates are shared by ≥ 2 keys; exclusive work per key does not stay ≥ c·w·log2 n. Not a per-key statement to aim at.
- CHARGING (each gate split equally among the keys it is alive for) RISES with n: min over keys and families of charge_i/(w·log2 n) is 0.25 (4,2), 1.27 (8,3), 2.46 (16,4), 3.18 (32,5) at w = log2 n (0.74, 1.80, 2.20 at w = 2log2 n for n = 4, 8, 16). So the charging measure stays ≥ a constant (≥ 0.25, and ≥ 1.27 from n = 8) across n = 4..32 for every family built — this is the per-key quantity that behaves like the conjecture (key i is charged ≳ c·w·log2 n), and it is the one to aim a proof at, as far as these constructions go.
- Caveats: constructions only; min over 5 bases only; the charge is ≥ the exclusive count by definition, and its growth reflects alive sets of size ≫ w·log2 n divided among many keys.
