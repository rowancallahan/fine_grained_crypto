# Bucket / counting sorters: cost per key (B2 and NAND)

Construction (tricks.build_bucket, verified): per key the 2^w − 1 indicators [key ≥ v] (decode), one 1-bit thermometer sort per value v over the n indicators (count: s_v[p] = [#keys ≥ v ≥ n − p] = [out_p ≥ v]), output bit j of position p = XOR of the thresholds s_v[p] over v ≡ 0 mod 2^(w−1−j) (emit). w = 1: the thermometer sort itself. Data: bucket_cost.json (script bucket_cost.py); phase.json for the network comparison.

## Exact formulas (B2, measured, all n)

- decode = n·(2^(w+1) − 2w − 2) gates (per key: 2, 8, 22, 52, 114 for w = 2..6);
- emit = n·(2^(w+1) − 2w − 2) gates (same count, by symmetry of the XOR decode);
- count = (2^w − 1)·T(n), T(n) = our best 1-bit sorter of n bits (T(32)=194, T(64)=414, T(128)=858; slope ≈ 6.9 per key);
- total ≈ n·[2·(2^(w+1) − 2w − 2) + 6.9·(2^w − 1)] + o(n) — per key ≈ 10.9·2^w − 4w − 11 (B2). Fixed overhead in 2^w: none beyond this per-key term (all parts are linear in n).

## Per-key cost vs checker per-key cost (slope between n = 64 and 128)

| w | bucket B2 per key | B2 checker per key 4w−2 | ratio | bucket NAND per key | NAND checker per key 5w−1 | ratio | n where bucket beats Batcher (B2) |
|---|---|---|---|---|---|---|---|
| 1 | 6.9 | 2 | 3.5 | 13.4 | 4 | 3.4 | 5 |
| 2 | 24.8 | 6 | 4.1 | 53.8 | 9 | 6.0 | 5 |
| 3 | 64.6 | 10 | 6.5 | 143.5 | 14 | 10.2 | 10 |
| 4 | 148.1 | 14 | 10.6 | 333.8 | 19 | 17.6 | 24 |
| 5 | 319.1 | 18 | 17.7 | 725.6 | 24 | 30.2 | 96 |
| 6 | 665.1 | 22 | 30.2 | 1520.1 | 29 | 52.4 | > 128 |

For w = 7, 8 (formula): B2 per key ≈ 10.9·2^w − 4w − 11 = 1356, 2747 vs checker 26, 30 (ratios ≈ 52, 92); networks win to beyond n = 128.

## Reading

- Bucket sorting is linear in n for fixed w, but its per-key cost is ≈ 11·2^w in B2 (≈ 25·2^w in NAND), against 4w − 2 (5w − 1) per key for the checker: the bucket per-key cost exceeds one comparison per key by the factor ≈ 2.7·2^w/w (B2), already 3.5× at w = 1 and > 10× from w = 4. The count part dominates: 2^w − 1 one-bit sorts at ≈ 7 gates per key each.
- It beats comparator networks only where networks pay ≈ 7w·log² n per key more than that: w = 1 (n ≥ 5), w = 2 (n ≥ 5), w = 3 (n ≥ 10), w = 4 (n ≈ 24), w = 5 (n ≈ 96).

## Forced functions (lower-bound flavour)

- In EVERY sorter the outputs are forced, and the MSB output layer IS a set of bucket thresholds: out_p MSB = [#keys with MSB 1 ≥ n − p], the 1-bit sort of the MSBs. So the top layer of any sorter computes n thresholds of one indicator vector.
- The other thresholds s_v[p] = [out_p ≥ v] (all v, p) are functions of the output key p alone (s_v[p] = [val(out_p) ≥ v]), so they are determined by the outputs but need extra gates to appear as wires; they are NOT forced as gate functions. Likewise the per-key indicators [key_i ≥ v] are not forced (a network never computes them). Output bit j of position p is the XOR over v ≡ 0 mod 2^(w−1−j) of s_v[p] — a function of the counts, but not itself a count.
- Consequence: the "decode + count" structure is a property of the bucket construction only; apart from the MSB layer (= one 1-bit sort, forced), no rank count [#keys ≥ v ≥ k] is forced in all sorters. This matches the two-key lead's span finding (only outputs are canonical).
