# n = 3, large w: best-key per-bit deaths

## Exact, 3-key plain pool (perbit/bestpos.py, truth tables, w ≤ 5)
Best key per circuit; per-position minimum over the pool.

| w | circuits | smallest | atom deaths by position | M drop by position | min total deaths / M drop | 5w−1 |
|---|---|---|---|---|---|---|
| 2 | 3642 | 38 | 7, 5 | 9, 9 | 14 / 19 | 9 |
| 3 | 2827 | 77 | 7, 11, 5 | 10, 16, 9 | 32 / 41 | 14 |
| 4 | 357 | 110 | 8, 11, 11, 10 | 10, 15, 16, 14 | 40 / 58 | 19 |
| 5 | 295 | 150 | 9, 12, 12, 12, 10 | 11, 15, 15, 16, 14 | 56 / 74 | 24 |

Interior bits settle at 11–12 atom deaths and 15–16 M drop. The first bit is the weakest (7–9).

## Sampled, w = 6, 8, 12, 16 (bigw/gen.py + an.py)
- NOT exhaustive. Functions are compared on P = 2048 structured random points (shared key prefixes of every length, plus all-0/all-1 keys).
- Circuits are 164 parametric constructions: comparator-network compositions of 2-key NAND sorters (borrow-chain or MSB-first comparator plus muxes), and rank-select.
- These circuits are bloated, about 45w gates against the pool's ~30w and the proved bound of 8w−1. Their death counts overstate what lean circuits lose and do not bound the worst case.
- Per-position min best-key atom deaths:
  - w=6: 12 at every position (13 at one bit).
  - w=8: 12 at every position (13 at one bit).
  - w=12: 12 on the high bits, dropping to 9–11 on the low bits.
  - w=16: 12 on the high bits, 9–11 on the low bits.
- The low-bit dips at w ≥ 12 coincide with M drops as small as 6. These are likely sampling artifacts: long common prefixes are rare in the sample, so distinct functions can agree on all sampled points.
- Totals are far above 5w−1 at every w.
