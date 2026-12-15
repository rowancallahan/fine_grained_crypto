# Key-kill adversary in the scope 2^w ≥ n, n ≥ 4

Claim being tested: for every key i, max over b ∈ {0,1} of the semantic kill of fixing key i to b^w is at least 5w−1 (NAND) or 4w−1 (B2).
A counterexample is a sorter and a key i for which both fixings kill ≤ 5w−2 (NAND) or ≤ 4w−2 (B2).

Measure: min over keys i of max over b of the kill (`perkey_scope.py`, data in `perkey_scope.json`).
- B2: `killprime.kill_table`, which merges complementary functions.
- NAND: `nand_tools.Kill.sem`, which does not merge complements.
- Truth tables are exact when n·w ≤ 16, i.e. for (4,2) and (4,3). Larger cells use signatures on 2048 random inputs. Signatures can only over-estimate the kill, by false merges.

Designs: Batcher, insertion, odd-even transposition, rank-and-route, bucket, best stored B2 sorter. NAND versions come from `to_nand` plus cleanup; the saved annealed NAND sorters in `nand/` are included as well. The per-key annealer (`anneal_perkey.py`, size cap 1.5×) minimises this measure directly.

| cell | B2 min (design) | 4w−1 | NAND min (design, size) | 5w−1 |
|---|---|---|---|---|
| (4,2) | 16 (bucket) | 7 | 28 (annealed, 66); per-key annealer 23 (size 67) | 9 |
| (4,3) | 30 (Batcher) | 11 | 50 (annealed, 128); per-key annealer 48 (size 122) | 14 |
| (5,3) | 44 (bucket) | 11 | 75 (bucket, 463) | 14 |
| (8,3) | 35 (bucket) | 11 | 65 (bucket, 853) | 14 |
| (8,4) | 63 (Batcher) | 15 | 162 (Batcher, 1279) | 19 |

Reading:
- No counterexample. Every minimum is at least 2.2× the threshold in B2 and 2.5× in NAND (23 vs 9 at (4,2)).
- Bucket circuits give the lowest B2 kill at (4,2), (5,3) and (8,3), where 2^w = n or is close. At (8,3) bucket gives 35 against Batcher's 45, so buckets do lower the kill when 2^w = n. Both stay about 3× above the threshold. At (8,4), where 2^w = 2n, bucket is worse (94 against 63).
- The NAND circuits at n ≥ 5 are direct mappings that have not been optimised, so those NAND numbers are loose. The B2 numbers are the meaningful ones there.
- SAT with the kill constraint encoded is not feasible at these sizes. The smallest in-scope cell needs about 66 NAND gates, and exact synthesis stops at about 15.
