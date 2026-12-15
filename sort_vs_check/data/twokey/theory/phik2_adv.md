# PhiLemmaK2 adversary (pk2_*), 2026-12-15

Scorer `pk2_lib.py` (rl = dim ker(restriction | span(1,inputs,non-output nontrivial classes of live cone)) - w, all keys, val 0^w and 1^w); validated equal to keyfix/phi.py `rl_noout` on 10 stored circuits (pk2_validate.py) and re-checked on every result below by `pk2_verify.py` (independent library, full wire set; run on `pk2_live_*.json` = live-cone-pruned circuits via `pk2_prune.py`).
Key fact used: only span(non-output classes) mod span(1,inputs) matters, so (monotone in the wire set) affine wires and affine shifts are free; rl = dim of {e in that span whose restriction to the key=const cube is affine}.

## New family: counting (thermometer) sorter with the XOR-hiding gadget as the bit sorter
G[m][v] = [key_m >= v] (v = 1..2^w-1); T[i][v] = i-th ascending bit of {G[m][v]}_m sorted by the w=1 gadget (n=3, `gadget3`) or by a (n,1) sorter found by annealing (`pk2_aff.py`, score 0 at (4,1),(5,1)); output bit j of sorted key i = XOR_v d_{j,v} T[i][v]. Builders: `pk2_build.py counting_gadget / counting_from`, `pk2_comp.py`.
| (n+1,w) | max_{sigma,c} rlSide | per-(key,side) | 4w-3 | 3w-1 | file |
|---|---|---|---|---|---|
| (3,1) | 0 | all 0 | 1 | 2 | pk2_live_cg_3_1.json |
| (3,2) | **4** | all six 4 | 5 | 5 | pk2_live_cg_3_2.json (33 gates; anneal from it did not improve: 4 runs x 100 s, gate-level and affine-free) |
| (5,2) | **4** | all ten 4 | 5 | 5 | pk2_live_cc_5_2.json (104 gates; class-exact: 4 outputs are complements, add NOT gates for Lean IsWire; class set unchanged) |
| (4,2) | 7 (keys 0,1: 4; keys 2,3: 7) | | 5 | 5 | pk2_live_cc_4_2.json; anneal from it: 5 (k8 also 5) |
| (3,3) | 11 (stored best 9) | all 11 | 9 | 8 | pk2_live_cg_3_3.json |
| (5,3) | 11 | all 11 | 9 | 8 | pk2_live_cc_5_3.json |
| (3,4) | 26 | | 13 | 11 | pk2_live_cg_3_4.json |
| (6,2) | 16 (6-bit sorter gadget only reached score 4 at (6,1)) | | 5 | 5 | not stored |
Counting family at n=3: 0,4,11,26,57 for w=1..5 (about 2^{w+1}-const): exponential in w because 2^w-1 thresholds, so it only wins at w=2.
Other starts (bitwise comparator network, odd-even counting sorter, random) annealed to 5-7 at (3,2) (pk2_anneal.py, gate-level soft-constraint SA); nothing below the k8 value except the counting+gadget family.

## Verdict so far
* PhiLemmaK2 3 false already at (3,1) (rl 0), and at (3,2),(5,2) the counting-gadget has score 4 < 4w-3 = 5 (K' = 4), and 4 < 3w-1 = 5, so the per-key drop w+rl = 6 = 4w-2 does NOT exceed the checker's 4w-2 per key there.
* w=3: best known 9 (> 3w-1 = 8; = 4w-3), counting gadget 11. So no evidence below 3w-1 for w >= 3, but the w=3 searches were weak (V=9 anneals ~35k it/100 s).
* Growth in w of the minimum: unknown; data (w:best) = 0, 4, 9 at n+1=3; counting gives exponential, comparators ~4w-3 to 5w. Hybrid (gadget on top bits + comparators below) not tried.
