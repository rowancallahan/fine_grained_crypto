# Adversarial kill' (semantic key-fixing kill) at w = 2, 4, 8, 16

Definition as in data/keyfix/SEMANTIC.md (lead/k8-column): fix key k := 0^w or 1^w; kill' = N − M, M = non-trivial classes (up to complement) in the backward cone of the residual (n−1)-key sorter outputs after constant propagation; N = classes of the sorter. Script: killprime.py; data: killprime_*.json/log. Function merging exact for n·w ≤ 16, else by signatures on 2048 random inputs (false merges can only lower M, so kill' there may be slightly OVERestimated; it is an approximation, not a bound). Designs: Batcher / insertion / odd-even transposition networks (shared-xor 7w−3 or 9-gate box at w=2), rank-and-route (shared pairwise comparisons), bucket (w ≤ 4). All circuits verified as sorters.

Adversary objective: minimise over designs the MAX over all 2n key fixings of kill'/w (the key step needs some fixing with large kill).

| w | n | best design | size | max kill'/w | min kill'/w (cheapest fixing) | mode |
|---|---|---|---|---|---|---|
| 2 | 3 | bucket | 30 | 8.0 | 8.0 | exact |
| 2 | 4 | bucket | 46 | 8.0 | 8.0 | exact |
| 2 | 5 | bucket | 68 | 8.0 | 6.5 | exact |
| 2 | 6 | bucket | 90 | 11.0 | 6.5 | exact |
| 2 | 7 | bucket | 109 | 8.0 | 6.5 | exact |
| 2 | 8 | bucket | 134 | 12.5 | 6.5 | exact |
| 4 | 3 | batcher | 75 | 12.5 | 8.0 | exact |
| 4 | 4 | batcher | 125 | 12.5 | 8.0 | exact |
| 4 | 5 | batcher | 225 | 23.0 | 12.0 | signature |
| 4 | 6 | batcher | 300 | 18.75 | 12.0 | signature |
| 4 | 7 | bucket | 713 | 23.5 | 18.75 | signature |
| 4 | 8 | batcher | 475 | 18.75 | 12.0 | signature |
| 8 | 3 | batcher | 159 | 13.25 | 8.0 | signature |
| 8 | 4 | batcher | 265 | 13.25 | 8.0 | signature |
| 8 | 5 | batcher | 477 | 24.0 | 12.0 | signature |
| 8 | 6 | batcher | 636 | 19.88 | 12.0 | signature |
| 8 | 7 | batcher | 848 | 26.5 | 15.38 | signature |
| 8 | 8 | batcher | 1007 | 19.88 | 12.0 | signature |
| 16 | 3 | batcher | 327 | 13.62 | 9.38 | signature |
| 16 | 4 | batcher | 545 | 13.62 | 9.69 | signature |
| 16 | 5 | batcher | 981 | 24.5 | 14.62 | signature |
| 16 | 6 | batcher | 1308 | 20.44 | 14.81 | signature |
| 16 | 7 | batcher | 1744 | 27.25 | 16.44 | signature |
| 16 | 8 | batcher | 2071 | 20.44 | 14.81 | signature |

## Reading

- Lowest achievable max-over-fixings kill'/w: **8.0 at w = 2** (bucket, n = 5, 7; exact), **12.5 at w = 4** (Batcher n = 3, 4; exact), **13.25 at w = 8**, **13.62 at w = 16** (Batcher n = 3, 4). For n ≥ 5 every design is higher (≥ 18.75 at w = 4, ≥ 19.9 at w = 8, ≥ 20.4 at w = 16).
- Even the CHEAPEST single fixing kills ≥ 8w in every design at w ≥ 4 (≥ 9.4w at w = 16). Sharing designs (rank-and-route: shared comparisons; bucket: shared thresholds) do not help at w ≥ 4 — removing a key still frees ≈ 2 comparators' worth (2·(7w−3)/w ≈ 13.6) in the best designs.
- Nothing comes near 5 (or 4) per bit at w ≥ 4; at w ≥ 8 the minimum is ≈ 13.25–13.6, matching the key-insertion data (keystep.md). The only design below 13 per bit is bucket at w = 2 (8 per bit), i.e. in the regime 2^w ≤ n; it does not scale to w ≥ 4 (bucket cost ~ 2^w).
- Caveat: these are constructions, not minimal sorters; a smarter sorter could kill less per fixing. They only show no design we can build gets below ~13 per bit at w ≥ 8.
