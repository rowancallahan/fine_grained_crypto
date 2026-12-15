# NAND study: checker tightening, kill measures of NAND sorters, XOR masking

All numbers are constructions / search data (upper bounds, or exhaustive-SAT minima where stated), not proofs. Circuits verified exhaustively (n*w <= 16). Code: nand_tools.py, nand_checker.py, nand_study.py, nand_pair.py, nand_full.py; data in nand/.

## Summary (10 lines)

1. Pair [a<=b] exact NAND minima: 2, 7, 12 for w=1,2,3 (all smaller sizes UNSAT); 5w-3 construction verified to w=5 (w=4,5 no lower proof); slope exactly 5/bit (carry step 5 and 2-bit block 10 are exact minima).
2. No cross-pair sharing at block level: 2 pairs x 1 bit with shared middle key is exactly 10 = 5+5; the only saving found is in the AND chain.
3. Full checker: exact w=1: 5, 8, 11 for n=3,4,5 (=3n-4 = (n-1)*2+(n-2)). Plain chain+AND tree costs (n-1)(5w-3)+2(n-2); a SAT-found 3-key tail (11 gates for two MSB steps + their AND) gives (3,w)=10w-5; annealing: (4,2)=23, (5,2)=30 (one below (n-1)(5w-3)+(n-2)=31).
4. Best nw-coefficients: large w: 5 per input bit (5nw-5w-2n+1 total); large n: about 5w-2 per key (5-2/w per bit) by data, 5w-1.5 per key by explicit grouped-tail construction.
5. Sorters (NAND) shrink a lot under window resynthesis (e.g. (3,2) 57->38, (4,2) 95->66, (4,3) 155->128, (4,4) 215->195, vs side_matrix 54/90/155/215), so earlier NAND sorter upper bounds were loose.
6. Kill of every sorter found, best-choice (max over fixings), semantic: ratio to the checker's per-unit cost (key: checker(n,w)-checker(n-1,w); layer: checker(n,w)-checker(n,w-1); bit: layer unit / n) is > 1 on all three axes for every (n,w) tested: key >= 2.0 (n>=3), layer >= 2.2 (n>=3), bit >= 3.0 (n>=3); (2,w) >= 1.6.
7. So yes, in this data the sorter loses strictly more than the checker pays on each axis; the margin grows with w on the key axis (ratio 2.0 at w=1 to 3.3-4.1 at w=3,4) and is ~3.5 for single bits (kill 12-16 vs ~4 per bit).
8. Caveat: kill-minimising annealing barely moved the best-choice kill (kill stays tied to size; mostly size reduction), so the adversary search is weak; numbers are constructions, not proofs.
9. XOR masking in NAND: semantic kill is blind to it (the unmasked wire merges with the original; unchanged). Structural (plain) kill: random masking raises it; greedy masking lowers the best-choice key plain kill only for w>=3 (e.g. (3,4): 71 -> 50 with +16 gates, kill/size 0.645 -> 0.397; (3,3) 53 -> 46 with +32), at 8 NAND overhead per mask; no effect at w<=2 or on the bit axis.
10. Masking therefore defeats the plain NAND gate-elimination count at best partially and only by dilution (overhead 8 per mask), not the function-level (semantic) count.

## 1. NAND checker (priority task)

### 1a. Single pair [a <= b], exact NAND minima (SAT, all smaller sizes UNSAT)

| w | 1 | 2 | 3 | 4 | 5 |
|---|---|---|---|---|---|
| exact / best known | 2 | 7 | 12 | 17 (construction; SAT timeout, no lower proof) | 22 (construction) |
| 5w-3 | 2 | 7 | 12 | 17 | 22 |

Slope exactly 5 per bit: carry step r' = maj(!a,b,r) has exact NAND minimum 5 (both carry polarities), a 2-bit block has exact minimum 10 (8,9 UNSAT), and 2 pairs x 1 bit sharing the middle key (5 inputs, 2 outputs) has exact minimum 10 for the four polarity combinations that are SAT up to 10 (no cross-pair sharing at block level). Construction (nand_checker.pair_nand): nb = NAND(b0,b0); r = NAND(a0,nb) (LSB), then per bit g3=NAND(a,r), g4=NAND(a,g3), g5=NAND(r,g3), g6=NAND(b,g4), r'=NAND(g5,g6).

### 1b. Full checker

Exact (SAT): w=1: n=3: 5, n=4: 8, n=5: 11 (= 3n-4 = (n-1)*2 + (n-2)). (3,2): >= 13 (12 UNSAT); 13, 14 unresolved (solver too slow).

Best known (NAND gates), constructions in nand/checker_*.json (gate g = wire N+g = NAND(a,b); inputs p = i*w+j, j=0 MSB):

| (n,w) | plain chain (n-1)(5w-3)+2(n-2) | + 3-key tail (nand_checker.tail_checker) | best (annealed) | (n-1)(5w-3)+(n-2) |
|---|---|---|---|---|
| (3,2) | 16 | 15 | 15 | 15 |
| (3,3) | 26 | 25 | 25 | 25 |
| (3,4) | 36 | 35 | 35 | 35 |
| (4,2) | 25 | 24 | 23 | 23 |
| (4,3) | 40 | 39 | 39 | 38 |
| (5,2) | 34 | 32 | 30 | 31 |

The 3-key tail (nand_checker.TAIL, 11 gates for the two MSB carry steps of pairs (k,k+1),(k+1,k+2) together with their AND, SAT-minimal, vs 12 separately) gives (3,w) = 10w-5.

Coefficients (multiplied out): chain+tail construction n*w-coefficient: 5nw - 5w - 2n + 1 for the best data (n<=4), i.e. 5 per input bit for large w and (5w-2)/w = 5 - 2/w per input bit for large n; with grouped tails for large n only 5w - 1.5 per key proven by construction.

## 2. Kill of NAND sorters (best-choice = max over choices of the fixing)

Definitions: see nand_tools.py docstring. sem = semantic kill (distinct functions, no complement merging, closure from the non-constant outputs); plain = gates removed by NAND constant propagation with inverter cancellation + dead code (no hashing/merging). Circuits per (n,w): best-size baseline families (batcher/insertion x tie/shared/mux/andmin, box22, bucket, counting) mapped to NAND and cleaned, then annealed (window resynthesis with random forced gates, slack 0) for size, then for each axis minimising the best-choice sem kill with size capped at the annealed size (tight) or 1.25x (loose). Row: min over all found sorters of best-choice kill (with its circuit size); checker marginal = best known checker size difference.

| (n,w) | sorter size base -> best | axis | min best-choice sem kill (size) | min best-choice plain kill | checker unit cost | ratio sem/unit |
|---|---|---|---|---|---|---|
| (2,1) | 5 -> 5 | bit | 5 (5, batcher+tie) | 5 (5) | 1.0 [layer unit / n] | 5.0 |
| (2,1) | 5 -> 5 | key | 5 (5, batcher+tie) | 5 (5) | 2.0 [checker(n,w)-checker(n-1,w)] | 2.5 |
| (2,1) | 5 -> 5 | layer | 5 (5, batcher+tie) | 5 (5) | 2.0 [checker(n,w)-checker(n,w-1)] | 2.5 |
| (2,2) | 19 -> 13 | bit | 6 (13, anneal_size) | 6 (19) | 2.5 [layer unit / n] | 2.4 |
| (2,2) | 19 -> 13 | key | 13 (13, anneal_size) | 13 (13) | 7.0 [checker(n,w)-checker(n-1,w)] | 1.9 |
| (2,2) | 19 -> 13 | layer | 8 (13, anneal_size) | 8 (13) | 5.0 [checker(n,w)-checker(n,w-1)] | 1.6 |
| (2,3) | 31 -> 26 | bit | 7 (26, anneal_size) | 6 (31) | 2.5 [layer unit / n] | 2.8 |
| (2,3) | 31 -> 26 | key | 26 (26, anneal_size) | 26 (26) | 12.0 [checker(n,w)-checker(n-1,w)] | 2.2 |
| (2,3) | 31 -> 26 | layer | 11 (27, anneal_layer_loose) | 11 (26) | 5.0 [checker(n,w)-checker(n,w-1)] | 2.2 |
| (2,4) | 43 -> 37 | bit | 7 (37, anneal_size) | 6 (43) | 2.5 [layer unit / n] | 2.8 |
| (2,4) | 43 -> 37 | key | 37 (37, anneal_size) | 37 (37) | 17.0 [checker(n,w)-checker(n-1,w)] | 2.2 |
| (2,4) | 43 -> 37 | layer | 11 (37, anneal_size) | 11 (37) | 5.0 [checker(n,w)-checker(n,w-1)] | 2.2 |
| (3,1) | 13 -> 11 | bit | 6 (11, anneal_size) | 6 (11) | 1.7 [layer unit / n] | 3.6 |
| (3,1) | 13 -> 11 | key | 6 (11, anneal_size) | 6 (11) | 3.0 [checker(n,w)-checker(n-1,w)] | 2.0 |
| (3,1) | 13 -> 11 | layer | 11 (11, anneal_size) | 11 (11) | 5.0 [checker(n,w)-checker(n,w-1)] | 2.2 |
| (3,2) | 57 -> 38 | bit | 12 (39, anneal_size) | 8 (57) | 3.3 [layer unit / n] | 3.6 |
| (3,2) | 57 -> 38 | key | 25 (38, anneal_key_loose) | 25 (38) | 8.0 [checker(n,w)-checker(n-1,w)] | 3.1 |
| (3,2) | 57 -> 38 | layer | 24 (38, anneal_key_loose) | 24 (38) | 10.0 [checker(n,w)-checker(n,w-1)] | 2.4 |
| (3,3) | 93 -> 77 | bit | 12 (78, anneal_bit_tight) | 8 (93) | 3.3 [layer unit / n] | 3.6 |
| (3,3) | 93 -> 77 | key | 51 (77, anneal_layer_loose) | 50 (77) | 13.0 [checker(n,w)-checker(n-1,w)] | 3.9 |
| (3,3) | 93 -> 77 | layer | 34 (77, anneal_layer_loose) | 33 (79) | 10.0 [checker(n,w)-checker(n,w-1)] | 3.4 |
| (3,4) | 129 -> 110 | bit | 12 (110, anneal_bit_tight) | 8 (129) | 3.3 [layer unit / n] | 3.6 |
| (3,4) | 129 -> 110 | key | 73 (110, anneal_size) | 71 (110) | 18.0 [checker(n,w)-checker(n-1,w)] | 4.1 |
| (3,4) | 129 -> 110 | layer | 33 (110, anneal_size) | 33 (110) | 10.0 [checker(n,w)-checker(n,w-1)] | 3.3 |
| (4,1) | 22 -> 21 | bit | 8 (21, anneal_size) | 8 (21) | 2.0 [layer unit / n] | 4.0 |
| (4,1) | 22 -> 21 | key | 8 (21, anneal_size) | 8 (21) | 3.0 [checker(n,w)-checker(n-1,w)] | 2.7 |
| (4,1) | 22 -> 21 | layer | 21 (21, anneal_size) | 21 (21) | 8.0 [checker(n,w)-checker(n,w-1)] | 2.6 |
| (4,2) | 95 -> 66 | bit | 13 (120, batcher+box22) | 8 (95) | 3.8 [layer unit / n] | 3.5 |
| (4,2) | 95 -> 66 | key | 28 (66, anneal_bit_tight) | 28 (66) | 8.0 [checker(n,w)-checker(n-1,w)] | 3.5 |
| (4,2) | 95 -> 66 | layer | 44 (66, anneal_layer_tight) | 44 (66) | 15.0 [checker(n,w)-checker(n,w-1)] | 2.9 |
| (4,3) | 155 -> 128 | bit | 12 (129, anneal_size) | 8 (155) | 4.0 [layer unit / n] | 3.0 |
| (4,3) | 155 -> 128 | key | 50 (129, anneal_size) | 50 (129) | 14.0 [checker(n,w)-checker(n-1,w)] | 3.6 |
| (4,3) | 155 -> 128 | layer | 61 (129, anneal_size) | 56 (129) | 16.0 [checker(n,w)-checker(n,w-1)] | 3.8 |
| (4,4) | 215 -> 195 | bit | 16 (196, anneal_bit_tight) | 8 (215) | 4.8 [layer unit / n] | 3.4 |
| (4,4) | 215 -> 195 | key | 77 (195, anneal_bit_loose) | 78 (196) | 23.0 [checker(n,w)-checker(n-1,w)] | 3.3 |
| (4,4) | 215 -> 195 | layer | 56 (196, anneal_key_loose) | 57 (197) | 19.0 [checker(n,w)-checker(n,w-1)] | 2.9 |

## 3. XOR masking in NAND

Base = annealed-size sorter. mask_circuit: pick wire v and an earlier wire m, v -> (v xor m) xor m (two 4-NAND XORs = 8 gates of overhead per mask), consumers use the unmasked wire. greedy = best of 25 random candidates per mask minimising the sum of the three best-choice PLAIN kills; random = a single random choice. NOTE: semantic kill is blind to this masking by construction (the unmasked wire has the same function as v and is merged with it, the mask gadget is never in the closure), so sem kill is unchanged; the structural (plain) kill is the meaningful column.

| (n,w) | k | mode | size (+overhead) | plain best-choice bit/key/layer | base plain | max-axis plain kill per size (key) | base | delta key kill per overhead gate |
|---|---|---|---|---|---|---|---|---|
| (2,1) | 1 | random | 13 (+8) | 13/13/13 | 5/5/5 | 1.000 | 1.000 | +1.00 |
| (2,1) | 1 | greedy | 13 (+8) | 13/13/13 | 5/5/5 | 1.000 | 1.000 | +1.00 |
| (2,1) | 2 | random | 21 (+16) | 21/21/21 | 5/5/5 | 1.000 | 1.000 | +1.00 |
| (2,1) | 2 | greedy | 21 (+16) | 21/21/21 | 5/5/5 | 1.000 | 1.000 | +1.00 |
| (2,1) | 4 | random | 37 (+32) | 37/37/37 | 5/5/5 | 1.000 | 1.000 | +1.00 |
| (2,1) | 4 | greedy | 37 (+32) | 37/37/37 | 5/5/5 | 1.000 | 1.000 | +1.00 |
| (2,1) | 8 | random | 69 (+64) | 69/69/69 | 5/5/5 | 1.000 | 1.000 | +1.00 |
| (2,1) | 8 | greedy | 69 (+64) | 69/69/69 | 5/5/5 | 1.000 | 1.000 | +1.00 |
| (2,2) | 1 | random | 21 (+8) | 14/21/16 | 6/13/8 | 1.000 | 1.000 | +1.00 |
| (2,2) | 1 | greedy | 21 (+8) | 11/21/16 | 6/13/8 | 1.000 | 1.000 | +1.00 |
| (2,2) | 2 | random | 29 (+16) | 22/29/24 | 6/13/8 | 1.000 | 1.000 | +1.00 |
| (2,2) | 2 | greedy | 29 (+16) | 13/29/16 | 6/13/8 | 1.000 | 1.000 | +1.00 |
| (2,2) | 4 | random | 45 (+32) | 27/45/40 | 6/13/8 | 1.000 | 1.000 | +1.00 |
| (2,2) | 4 | greedy | 45 (+32) | 9/45/18 | 6/13/8 | 1.000 | 1.000 | +1.00 |
| (2,2) | 8 | random | 77 (+64) | 51/77/64 | 6/13/8 | 1.000 | 1.000 | +1.00 |
| (2,2) | 8 | greedy | 77 (+64) | 21/77/32 | 6/13/8 | 1.000 | 1.000 | +1.00 |
| (2,3) | 1 | random | 34 (+8) | 14/34/16 | 6/26/11 | 1.000 | 1.000 | +1.00 |
| (2,3) | 1 | greedy | 34 (+8) | 6/34/16 | 6/26/11 | 1.000 | 1.000 | +1.00 |
| (2,3) | 2 | random | 42 (+16) | 20/42/27 | 6/26/11 | 1.000 | 1.000 | +1.00 |
| (2,3) | 2 | greedy | 42 (+16) | 10/42/16 | 6/26/11 | 1.000 | 1.000 | +1.00 |
| (2,3) | 4 | random | 58 (+32) | 29/58/35 | 6/26/11 | 1.000 | 1.000 | +1.00 |
| (2,3) | 4 | greedy | 58 (+32) | 14/58/20 | 6/26/11 | 1.000 | 1.000 | +1.00 |
| (2,3) | 8 | random | 90 (+64) | 61/67/64 | 6/26/11 | 0.744 | 1.000 | +0.64 |
| (2,3) | 8 | greedy | 90 (+64) | 18/51/37 | 6/26/11 | 0.567 | 1.000 | +0.39 |
| (2,4) | 1 | random | 45 (+8) | 12/45/19 | 7/37/11 | 1.000 | 1.000 | +1.00 |
| (2,4) | 1 | greedy | 45 (+8) | 7/45/19 | 7/37/11 | 1.000 | 1.000 | +1.00 |
| (2,4) | 2 | random | 53 (+16) | 20/53/27 | 7/37/11 | 1.000 | 1.000 | +1.00 |
| (2,4) | 2 | greedy | 53 (+16) | 14/53/19 | 7/37/11 | 1.000 | 1.000 | +1.00 |
| (2,4) | 4 | random | 69 (+32) | 27/69/34 | 7/37/11 | 1.000 | 1.000 | +1.00 |
| (2,4) | 4 | greedy | 69 (+32) | 13/62/19 | 7/37/11 | 0.899 | 1.000 | +0.78 |
| (2,4) | 8 | random | 101 (+64) | 36/101/40 | 7/37/11 | 1.000 | 1.000 | +1.00 |
| (2,4) | 8 | greedy | 101 (+64) | 15/72/24 | 7/37/11 | 0.713 | 1.000 | +0.55 |
| (3,1) | 1 | random | 19 (+8) | 14/14/19 | 6/6/11 | 0.737 | 0.545 | +1.00 |
| (3,1) | 1 | greedy | 19 (+8) | 14/14/19 | 6/6/11 | 0.737 | 0.545 | +1.00 |
| (3,1) | 2 | random | 27 (+16) | 22/22/27 | 6/6/11 | 0.815 | 0.545 | +1.00 |
| (3,1) | 2 | greedy | 27 (+16) | 14/14/27 | 6/6/11 | 0.519 | 0.545 | +0.50 |
| (3,1) | 4 | random | 43 (+32) | 38/38/43 | 6/6/11 | 0.884 | 0.545 | +1.00 |
| (3,1) | 4 | greedy | 43 (+32) | 30/30/43 | 6/6/11 | 0.698 | 0.545 | +0.75 |
| (3,1) | 8 | random | 75 (+64) | 53/53/75 | 6/6/11 | 0.707 | 0.545 | +0.73 |
| (3,1) | 8 | greedy | 75 (+64) | 7/7/75 | 6/6/11 | 0.093 | 0.545 | +0.02 |
| (3,2) | 1 | random | 47 (+8) | 20/34/33 | 12/26/25 | 0.723 | 0.667 | +1.00 |
| (3,2) | 1 | greedy | 47 (+8) | 12/32/33 | 12/26/25 | 0.681 | 0.667 | +0.75 |
| (3,2) | 2 | random | 55 (+16) | 28/42/41 | 12/26/25 | 0.764 | 0.667 | +1.00 |
| (3,2) | 2 | greedy | 55 (+16) | 12/34/33 | 12/26/25 | 0.618 | 0.667 | +0.50 |
| (3,2) | 4 | random | 71 (+32) | 38/56/57 | 12/26/25 | 0.789 | 0.667 | +0.94 |
| (3,2) | 4 | greedy | 71 (+32) | 12/45/24 | 12/26/25 | 0.634 | 0.667 | +0.59 |
| (3,2) | 8 | random | 103 (+64) | 68/90/84 | 12/26/25 | 0.874 | 0.667 | +1.00 |
| (3,2) | 8 | greedy | 103 (+64) | 12/80/33 | 12/26/25 | 0.777 | 0.667 | +0.84 |
| (3,3) | 1 | random | 87 (+8) | 12/53/41 | 9/53/33 | 0.609 | 0.671 | +0.00 |
| (3,3) | 1 | greedy | 87 (+8) | 13/53/33 | 9/53/33 | 0.609 | 0.671 | +0.00 |
| (3,3) | 2 | random | 95 (+16) | 17/61/49 | 9/53/33 | 0.642 | 0.671 | +0.50 |
| (3,3) | 2 | greedy | 95 (+16) | 13/51/41 | 9/53/33 | 0.537 | 0.671 | -0.12 |
| (3,3) | 4 | random | 111 (+32) | 17/85/65 | 9/53/33 | 0.766 | 0.671 | +1.00 |
| (3,3) | 4 | greedy | 111 (+32) | 16/46/43 | 9/53/33 | 0.414 | 0.671 | -0.22 |
| (3,3) | 8 | random | 143 (+64) | 37/96/81 | 9/53/33 | 0.671 | 0.671 | +0.67 |
| (3,3) | 8 | greedy | 143 (+64) | 12/60/46 | 9/53/33 | 0.420 | 0.671 | +0.11 |
| (3,4) | 1 | random | 118 (+8) | 10/79/33 | 10/71/33 | 0.669 | 0.645 | +1.00 |
| (3,4) | 1 | greedy | 118 (+8) | 12/71/33 | 10/71/33 | 0.602 | 0.645 | +0.00 |
| (3,4) | 2 | random | 126 (+16) | 12/87/49 | 10/71/33 | 0.690 | 0.645 | +1.00 |
| (3,4) | 2 | greedy | 126 (+16) | 17/50/41 | 10/71/33 | 0.397 | 0.645 | -1.31 |
| (3,4) | 4 | random | 142 (+32) | 20/95/57 | 10/71/33 | 0.669 | 0.645 | +0.75 |
| (3,4) | 4 | greedy | 142 (+32) | 15/65/40 | 10/71/33 | 0.458 | 0.645 | -0.19 |
| (3,4) | 8 | random | 174 (+64) | 25/67/62 | 10/71/33 | 0.385 | 0.645 | -0.06 |
| (3,4) | 8 | greedy | 174 (+64) | 17/65/55 | 10/71/33 | 0.374 | 0.645 | -0.09 |
| (4,1) | 1 | random | 29 (+8) | 16/16/29 | 8/8/21 | 0.552 | 0.381 | +1.00 |
| (4,1) | 1 | greedy | 29 (+8) | 15/15/29 | 8/8/21 | 0.517 | 0.381 | +0.88 |
| (4,1) | 2 | random | 37 (+16) | 24/24/37 | 8/8/21 | 0.649 | 0.381 | +1.00 |
| (4,1) | 2 | greedy | 37 (+16) | 16/16/37 | 8/8/21 | 0.432 | 0.381 | +0.50 |
| (4,1) | 4 | random | 53 (+32) | 39/39/53 | 8/8/21 | 0.736 | 0.381 | +0.97 |
| (4,1) | 4 | greedy | 53 (+32) | 8/8/53 | 8/8/21 | 0.151 | 0.381 | +0.00 |
| (4,1) | 8 | random | 85 (+64) | 56/56/85 | 8/8/21 | 0.659 | 0.381 | +0.75 |
| (4,1) | 8 | greedy | 85 (+64) | 8/8/85 | 8/8/21 | 0.094 | 0.381 | +0.00 |
| (4,2) | 1 | random | 76 (+8) | 11/37/51 | 11/29/45 | 0.487 | 0.426 | +1.00 |
| (4,2) | 1 | greedy | 76 (+8) | 11/29/53 | 11/29/45 | 0.382 | 0.426 | +0.00 |
| (4,2) | 2 | random | 84 (+16) | 26/45/61 | 11/29/45 | 0.536 | 0.426 | +1.00 |
| (4,2) | 2 | greedy | 84 (+16) | 11/29/59 | 11/29/45 | 0.345 | 0.426 | +0.00 |
| (4,2) | 4 | random | 100 (+32) | 25/45/75 | 11/29/45 | 0.450 | 0.426 | +0.50 |
| (4,2) | 4 | greedy | 100 (+32) | 11/36/66 | 11/29/45 | 0.360 | 0.426 | +0.22 |
| (4,2) | 8 | random | 132 (+64) | 33/69/99 | 11/29/45 | 0.523 | 0.426 | +0.62 |
| (4,2) | 8 | greedy | 132 (+64) | 11/37/74 | 11/29/45 | 0.280 | 0.426 | +0.12 |
| (4,3) | 1 | random | 137 (+8) | 12/58/56 | 10/50/56 | 0.423 | 0.388 | +1.00 |
| (4,3) | 1 | greedy | 137 (+8) | 10/58/54 | 10/50/56 | 0.423 | 0.388 | +1.00 |
| (4,3) | 2 | random | 145 (+16) | 18/64/56 | 10/50/56 | 0.441 | 0.388 | +0.88 |
| (4,3) | 2 | greedy | 145 (+16) | 10/50/56 | 10/50/56 | 0.345 | 0.388 | +0.00 |
| (4,3) | 4 | random | 161 (+32) | 20/63/80 | 10/50/56 | 0.391 | 0.388 | +0.41 |
| (4,3) | 4 | greedy | 161 (+32) | 17/48/61 | 10/50/56 | 0.298 | 0.388 | -0.06 |
| (4,3) | 8 | random | 193 (+64) | 31/98/85 | 10/50/56 | 0.508 | 0.388 | +0.75 |
| (4,3) | 8 | greedy | 193 (+64) | 10/71/61 | 10/50/56 | 0.368 | 0.388 | +0.33 |

