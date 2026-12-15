# KeyStep conjecture vs constructions (w = 8, 16, 32)

Conjecture `KeyStepLin 5 8 16 3`: for w ≥ 16, n ≥ 3, N(n+1,w) ≥ N(n,w) + 5w − 8, implying
sorter(n,w) ≥ 6w + (n−3)(5w−8). Data: `keystep.json` (script `keystep.py`), best of Batcher /
odd-even transposition / insertion networks with the shared-xor 7w−3 two-key sorter, and
rank-and-route (tricks.build_rank); verified by random + structured testing (exhaustive only at n·w ≤ 16).
Bucket/counting/radix are infeasible or far worse at these widths (cost ~ n·2^w resp. ~ n²w², see tricks.md).

**Result: no disproof.** Every verified sorter is 3.2×–7.2× ABOVE 6w + (n−3)(5w−8); the closest
cell is n = 4 (w=16: 545 vs 168; w=32: 1105 vs 344).

Per-key increments sorter(n+1,w) − sorter(n,w) of the best construction, in units of w:

| n→n+1 | w=8 | w=16 | w=32 |
|---|---|---|---|
| 2→3, 3→4 | 13.25 | 13.62 | 13.81 |
| 5→6, 7→8 | 19.9 | 20.4 | 20.7 |
| 4→5, 6→7, 9→10 | 26.5 | 27.25 | 27.6 |
| 8→9 | 59.6 | 61.3 | 62.2 |

- Lowest per-key coefficient reached for w ≥ 8: **≈ 13.3–13.8·w per key** (= 2 comparators of 7w−3), at n = 2→3 and 3→4. It is never below 2·(7w−3) because every added key costs ≥ 2 comparators in these networks (log2-many on average), and the cheapest two-key sorter we have at large w is 7w−3 (proved lower bound 4w−1).
- Insertion of one key into n sorted keys as a dedicated circuit (n comparisons ≈ n(4w−3) plus a 2-way mux per output bit ≈ 3w(n+1)) costs ≈ 7nw: no better than 2 comparators for n ≥ 2.
- So the constructions suggest a per-key cost of order (7w)·(comparators added), i.e. Θ(w log n) per key, and NO construction beats a·w per key for any a ≤ 13 at these sizes. The conjectured 5w − 8 is far below everything constructed; the data neither refutes nor tests it. The gap is already in the base: sorter(3,w) best = 21w − 9 vs the conjecture's 6w (the proved lower bound 2nw + n − 3 at n = 3).
- The only lever that could approach 5w per key is a much cheaper two-key sorter (between the proved 4w − 1 and our 7w − 3) or non-network sharing across comparators; neither was found here.
