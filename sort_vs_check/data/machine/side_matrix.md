# Side models: NAND-only size and AND-count (constructions, upper bounds)

All circuits verified (exhaustive for n·w ≤ 16, else random + structured). Entry: checker / sorter (sorter ÷ checker). Script side_matrix.py, data side_matrix.json; mapper/counter sidebases.py.

**NAND-only size.** Lazy-polarity mapping of the best B2 construction among several families (AND-class gate → 1 NAND, XOR-class → 4 NAND, inverters only where a polarity is needed, cached), re-verified as a NAND circuit. XOR-free families were added because XOR costs 4: majority-carry comparison c' = maj(¬a, b, c) (4 AND-class gates per bit) and mux swap (6 per bit).

| w \ n | 2 | 3 | 4 | 5 | 8 |
|---|---|---|---|---|---|
| 1 | 2 / 5 (2.50) | 6 / 14 (2.33) | 10 / 22 (2.20) | 14 / 34 (2.43) | 26 / 70 (2.69) |
| 2 | 8 / 18 (2.25) | 17 / 54 (3.18) | 26 / 90 (3.46) | 35 / 162 (4.63) | 62 / 317 (5.11) |
| 3 | 14 / 31 (2.21) | 28 / 93 (3.32) | 42 / 155 (3.69) | 56 / 279 (4.98) | 98 / 589 (6.01) |
| 4 | 20 / 43 (2.15) | 39 / 129 (3.31) | 58 / 215 (3.71) | 77 / 387 (5.03) | 134 / 817 (6.10) |
| 8 | 44 / 91 (2.07) | 83 / 273 (3.29) | 122 / 455 (3.73) | 161 / 819 (5.09) | 278 / 1729 (6.22) |

Formulas (from the data): NAND checker ≈ (n−1)(4w+1)+… (majority-carry ripple; w=1: 2(n−1)), NAND two-key sorter = 10w + c (majority compare 4/bit with ties don't-care + mux swap 6/bit); NAND sorter ≈ comparators × (10w+c); counting/bucket wins only for w=1 (n≥5) and w=2 (n=8).

**AND-count** (XOR, XNOR, NOT free).

| w \ n | 2 | 3 | 4 | 5 | 8 |
|---|---|---|---|---|---|
| 1 | 1 / 2 (2.00) | 3 / 6 (2.00) | 5 / 10 (2.00) | 7 / 12 (1.71) | 13 / 27 (2.08) |
| 2 | 2 / 3 (1.50) | 5 / 9 (1.80) | 8 / 15 (1.88) | 11 / 27 (2.45) | 20 / 57 (2.85) |
| 3 | 3 / 5 (1.67) | 7 / 15 (2.14) | 11 / 25 (2.27) | 15 / 45 (3.00) | 27 / 95 (3.52) |
| 4 | 4 / 7 (1.75) | 9 / 21 (2.33) | 14 / 35 (2.50) | 19 / 63 (3.32) | 34 / 133 (3.91) |
| 8 | 8 / 15 (1.88) | 17 / 45 (2.65) | 26 / 75 (2.88) | 35 / 135 (3.86) | 62 / 285 (4.60) |

Formulas (exact for these constructions): AND checker = (n−1)·w + (n−2) (ripple: LSB LE + one AND per further bit via mux = b ⊕ (xnor(a,b) ∧ (c ⊕ b)), then an AND chain); AND two-key sorter = 2w − 1 (w ≥ 2; `cmpx_andmin`: ties don't-care so the LSB carry is b itself, one AND per further bit for the carry, one AND per bit for the swap mask e_j = d_j ∧ ¬r); AND sorter = comparators × (2w − 1); w = 1: comparators × 2, or counting (FA: 2 AND per full adder) for n ≥ 5.

## Reading

- Neither side model makes the ratio tend to 1 at these sizes. NAND: sorter/checker ≈ 2.1 at n = 2 (91/44 at w = 8), 3.3 at n = 3, 3.7 at n = 4, 6.2 at (8, 8). AND-count: ≈ 2 at n = 2 ((2w−1)/w), 2.6–2.7 at n = 3, 2.9 at n = 4, 4.6 at (8, 8). So there is a gap to prove in both models (if the constructions are near-optimal).
- AND-count is the friendliest: the two-key step costs 2w − 1 ANDs against w for one comparison in the checker, i.e. exactly the "compare + move, 1 AND each per bit" picture; the per-comparator ratio is 2 − 1/w.
- These are constructions (upper bounds). SAT minima at tiny cells come from the k8 lead (NAND) and the two-key lead (AND-count).
