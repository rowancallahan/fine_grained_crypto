# Phase change: sorter/checker ratio vs n at fixed w

Best verified construction (Batcher network with best two-key sorter, or bucket/counting: per-value indicators + one 1-bit thermometer sort each; w=1: counting/FA recursion) divided by the checker (n−1)(4w−3)+(n−2). Verified exhaustively for nw ≤ 16, else random+structured. Data: phase.json (script phase.py). Constructions are upper bounds, not minimal sizes.

| w | ratio at n = 2,4,8,16,32,64,128 | best construction switches network→bucket at n | 2^w | saturation (fixed w, n→∞) |
|---|---|---|---|---|
| 1 | 2.00, 2.00, 2.62, 2.97, 3.18, 3.31, 3.39 | 5 | 2 | ≈ 3.5 (bucket slope 6.9/key ÷ checker 4w−2) |
| 2 | 1.80, 2.65, 3.27, 3.62, 3.84, 3.97, 4.05 | 5 | 4 | ≈ 4.1 (bucket slope 24.8/key ÷ checker 4w−2) |
| 3 | 2.00, 3.10, 4.96, 5.76, 6.05, 6.24, 6.35 | 10 | 8 | ≈ 6.5 (bucket slope 64.6/key ÷ checker 4w−2) |
| 4 | 1.92, 3.05, 4.90, 7.54, 9.97, 10.24, 10.41 | 24 | 16 | ≈ 10.6 (bucket slope 148.1/key ÷ checker 4w−2) |
| 5 | 1.88, 3.02, 4.86, 7.49, 10.97, 15.34, 17.47 | 96 | 32 | ≈ 17.7 (bucket slope 319.1/key ÷ checker 4w−2) |
| 6 | 1.86, 3.00, 4.84, 7.47, 10.94, 15.29, 20.54 | > 128 | 64 | ≈ 30.2 (bucket slope 665.1/key ÷ checker 4w−2) |
| 7 | 1.84, 2.99, 4.83, 7.45, 10.91, 15.26, 20.50 | > 128 | 128 | ≈ 52.3 (bucket slope 1361.1/key ÷ checker 4w−2) |
| 8 | 1.83, 2.98, 4.82, 7.44, 10.90, 15.23, 20.47 | > 128 | 256 | ≈ 91.4 (bucket slope 2741.1/key ÷ checker 4w−2) |

## Reading

- For each fixed w the best ratio rises with n while networks win (like log² n·7w per key / 4w), then the bucket/counting construction takes over and the ratio flattens to a constant c(w)·2^w/(4w−2). The switch happens at n ≈ 2^w … 2^(w+1.5): w=1 n≥5, w=2 n≥5, w=3 n≥9, w=4 n≈20–24, w=5 n≈96 (beyond 2^w because the bucket constant is large).
- So the phase boundary is the curve n ≈ 2^w (up to a constant factor), not a fixed cell: below it (n ≪ 2^w) the constructions grow like log n (networks); above it (n ≫ 2^w) the ratio is bounded by a constant depending on w only, which itself grows like 2^w/w.
- Saturation values are per-key slopes of the verified bucket/counting circuits at the largest built n divided by the checker per-key cost; they are upper bounds on the true limiting ratio (the minimum circuits may be smaller).
- Upper-bound proof side (fixed w ⇒ sorter ≤ c(w)·n): not yet formalised; see the status note in the report.
