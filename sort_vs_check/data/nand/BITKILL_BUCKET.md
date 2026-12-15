# Per-bit key-removal kill for NAND bucket (counting) sorters (data only)

Question: the B2 bucket sorter (5,3) has MSB-first per-bit kill profile [24,10,3] (last bit 3 < 4). Does a NAND bucket sorter break the NAND per-bit target (>=5 per bit, >=4 at the last bit, sum 5w-1)?

## Method (scripts in `bitkill_bucket/`)
- `bbuild.py`: B2 bucket circuit = `tricks.build_bucket` (copied unchanged to `bitkill_bucket/mm/` from origin/lead/machine-motif: per key the 2^w-1 indicators [key>=v], one 1-bit thermometer sort per value v, output bit = XOR of thresholds), thermometer variants `best`/`net`/`fa`/`pair` (programs.THERMO); mapped to NAND with `sidebases.to_nand` (lazy polarity: AND-class gate = 1 NAND on the needed literal polarities, XOR-class = 4 NAND, cached inverters). For (5,3) the two-key lead's B2 json (`b2pb_bucket_5_3.json`, 192 gates) is also mapped (it equals variant fa/best: identical NAND circuit, deduplicated). Gate lists are pruned to live gates.
- `brun.py n w`: verify, then for every circuit, every key k and side s in {0,1}: fix k's bits to s one at a time from the MSB; per-bit kill_j = M(S_j)-M(S_{j+1}), M = # distinct non-atom (non-const, non-literal) live-gate functions (bklib.analyze for side 0, with the D1..D5 category split; a generic copy for side 1). `bagg.py` aggregates and merges with the comparator data (`bitkill/out/cell_*.json`). Raw: `out/bcell_n_w.json`, `out/bagg_out.txt`, `out/log_8_3.txt`.
- Verification: (4,2),(4,3),(5,3),(6,3),(5,4),(7,3) exhaustive over all 2^N inputs (N = 8..21). (8,3) has 24 inputs: NOT exhaustive, 40000 random inputs (half from {0,1,6,7} for ties/extremes); the (8,3) circuits use exactly the code verified exhaustively at (7,3) and the (n,w) builder is generic. Cap: each (8,3) circuit ~2 min (4 circuits ~8 min total on 2 procs); everything else seconds.

## NAND sizes
| cell | circuits (NAND gates) |
|---|---|
| (4,2) | best 108, fa 130, pair 120 (net = best) |
| (4,3) | best 322, fa 373, pair 348 |
| (5,3) | best=fa=B2json 479, net 481, pair 487 |
| (6,3) | best 587, net 609, fa 647 (pair = best) |
| (7,3) | best 734, net 768, fa 746, pair 768 |
| (8,3) | best 881, net 896, fa 914, pair 868 |
| (5,4) | best 1154, net 1157, fa 1154 (dup of best), pair 1173 |
(The NAND bucket sorters are 2.1-2.5x the B2 size, larger than the comparator-network NAND sorters; irrelevant here, only the kill profile matters.)

## Result: per-position kill, minimum over all circuits and all keys (MSB first)
| cell | side 0 | side 1 | comparator min (BITKILL.md) | 5w-1 |
|---|---|---|---|---|
| (4,2) | [20, 6] sum 26 | [15, 7] sum 22 | [8, 8] | 9 |
| (4,3) | [46, 19, 6] sum 71 | [37, 21, 7] sum 65 | [9, 15, 8] | 14 |
| (5,3) | [45, 19, 6] sum 70 | [37, 21, 7] sum 65 | [11, 24, 12] | 14 |
| (6,3) | [45, 19, 5] sum 69 | [37, 21, 7] sum 65 | - | 14 |
| (7,3) | [41, 17, 5] sum 63 | [37, 21, 7] sum 65 | - | 14 |
| (8,3) | [41, 17, 5] sum 63 | [37, 21, 7] sum 65 | [16, 25, 22] | 14 |
| (5,4) | [97, 45, 19, 6] sum 167 | [81, 49, 21, 7] sum 158 | - | 19 |
Per circuit/key detail (min and max over keys, best and worst key) is in `out/bagg_out.txt`.

Findings:
1. The bucket profile IS front-loaded (first bit 37-97, middle 17-49, last 5-7), but in NAND the last-bit kill never goes below 5: minimum 5 (side 0, (6,3) fa, (7,3) fa, (8,3) pair; key-minimised), 6 at (4,x),(5,3),(5,4), 7 side 1. So NO position is < 5 and the last-bit kill is >= 5 > 4: the B2 value 3 does not survive the NAND mapping (B2 last-bit kill 3 maps to 5-6 NAND-distinct functions: at the minimiser D1 1, D2 1, D5 2, merge 1; the XOR gadgets/inverters add distinct functions). No circuit/key/side violates the target (0 violations), and at the last bit the bucket data is the tightest data seen (5), tighter than comparators (8).
2. Sum per key: min total over keys 63-167 vs 5w-1 = 9..19; the sum is met by 4.5x or more, and the front position is huge (>=37). So total-style (amortised) kill >= 5w-1 holds with large slack.
3. Side: side 1 (key := all ones, key becomes max, its position is the last output) gives a flatter profile [37,21,7] (identical across n for the best variants), side 0 a more front-loaded one. The last-bit minimum is 5 for side 0 and 7 for side 1; the minimum over sides is 5. Mixed side does not go below 5 either.
4. Adaptive key: the worst key is the bound. Key choice moves the profile by little for the central keys (e.g. (5,3) fa: [45,19,6]..[49,21,7]; (8,3) pair: min [41,17,5], max over keys [77,35,11]). Choosing the best key per circuit (e.g. key 7 at (8,3): [77,35,11]) raises every position, but never changes which positions are tight (the last). The min over keys is attained at an interior key (key 2) for n >= 5; the lowest-index keys are not worse.

## What the combined data (comparator + bucket) supports for NandBitKill
Per-position minima over everything measured (comparator networks, annealed circuits, bucket sorters, sides 0 and 1):
- j = 0: >= 8 (comparator (4,2)); bucket >= 37.
- middle j: >= 15 (comparator), bucket >= 17.
- last j = w-1: >= 5 (bucket (6,3)/(7,3)/(8,3) side 0), comparators >= 8.
So the data supports the uniform statement c(w,j) = 5 for j < w-1 and c(w,w-1) = 4, with sum 5w-1, with no violation and slack at least 1 at the tightest position (last bit of bucket sorters, observed 5, needed 4); front-loaded c (e.g. c(w,0) large) is also supported but only as an observation (first-bit kills 8-97). Observed minima do not support any c(w,j) < 4 being needed, nor a profile where kill < 5 at some position: the bucket sorters that were front-loaded in B2 are not in NAND. The statement the data supports is therefore "per bit >= 5 (>= 4 at the last bit)", which implies the total 5w-1; the lower observed values (5,6) at the last bit of bucket sorters show the last-bit constant 4 is the right place for the slack, and that 5 per bit uniformly (sum 5w) holds in all data too ((6,3),(7,3),(8,3) last-bit min exactly 5).
Caveats: finite data; the NAND mapping is the lazy-polarity technology mapper, not an optimised NAND circuit (a NAND-native construction or a size/kill annealer on the bucket circuit might reduce the last-bit kill below 5, as B2 did to 3); (8,3) verified by random testing only; side-1 categories not computed.
