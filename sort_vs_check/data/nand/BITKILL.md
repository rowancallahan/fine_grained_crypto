# Per-bit key-removal kill (NAND sorters, data only)

Setup: for key k, fix its bits to 0 one at a time from the MSB (side 0, key k becomes the min). S_j = live family with key k's top j bits := 0;
M(S_j) = # distinct non-atom (non-constant, non-literal) functions among live gates (live set of the original circuit). Per-bit kill at position j = M(S_j) - M(S_{j+1}), j = 0..w-1.
Target: kill >= 5 at j < w-1, >= 4 at j = w-1 (sum 5w-1).

Scripts (`bitkill/`): `bklib.py` (analysis + circuit builders + verification), `run_cell.py n w` (writes `bitkill/out/cell_n_w*.json`: Ms, kills, categories per circuit, key, j), `agg.py` (summary, saved in `bitkill/out/agg_out.txt`).
Categories (exclusive, priority order; sum = kill is asserted for every instance): D1 = class of output min_j (output wire j of rank-0 block) dying to a constant; D2/D3 = classes of the two fan-ins of that output gate that die to a constant (distinct non-atoms, not D1); D4 = classes containing a direct reader NAND(x_{k,j}, g) (die to const 1), not D1-3; D5 = other dying classes containing a gate that consumes a D4-class wire or a wire equal to x_{k,j} / not x_{k,j} in S_j, plus merge groups containing such a class; rc/ra/rm = remaining const / atom / merge.

Circuits per cell: all machine-motif NAND sorters (`circ_sort_n_w_*`, 15 for (4,2),(4,3)), the keykill-annealed ones, keystep_adv best/annealed, width/out, and NAND sorting networks built with the 11w-3 comparator (`constructions.py` swap cell + ripple comparator): standard/OEM/insertion/bubble/bitonic networks where valid. (5,3) has no machine-motif seeds in the branch, so 7 circuits. (8,3): optimal 19-comparator network and Batcher OEM network, 570 gates each (a bitonic 24-comparator net was OOM-killed, not run). Both (8,3) circuits take ~100 s each (N=24, 16M-bit truth tables).
Verification: (4,2),(4,3),(5,3) exhaustive over all 2^N inputs (numpy). (8,3), 24 inputs: NOT exhaustive: 40000 random inputs (half with keys drawn from {0,1,6,7} to force ties/extremes); additionally both networks were checked to sort by the 0-1 principle on the comparator network (all 2^8 patterns), and the 2-sorter cell is the exhaustively verified `sorter2` of constructions.py.

## Result: per-bit kill, minimum over all circuits and all keys (instance in brackets)
| cell | #circ / (circ,key) | min kill j=0 | j=1 | j=2 | target | sum min |
|---|---|---|---|---|---|---|
| (4,2) | 29 / 116 | 8 (ks_anneal_4_2_best_11, key0) | 8 (mm_BASE, key0; also kk_a42, many) | - | 5, 4 | 19 (>=9) |
| (4,3) | 28 / 112 | 9 (mm_anneal_bit_loose, key0; kk_a43_1, ks_best) | 15 (mm_anneal_layer_*, mm_anneal_size) | 8 (mm_BASE, kk_a43, ks_*...) | 5,5,4 | 38 (>=14) |
| (5,3) | 7 / 35 | 11 (ks_best_5_3, key0) | 24 (ks_anneal_5_3_net-opt1_1) | 12 (ks_best_5_3, key2) | 5,5,4 | 53 |
| (8,3) | 2 / 16 | 16 (net_oem19/opt19, key0) | 25 (key7) | 22 (key7) | 5,5,4 | 66 |

So the threshold (>=5 for j<w-1, >=4 at j=w-1) holds with zero violations in every (circuit,key,j), with margin: observed minima are 8..25, always >= 8 even at the last bit. Data-supported c(j): (4,2) [8,8]; (4,3) [9,15,8]; (5,3) [11,24,12]; (8,3) [16,25,22]. The sum >= 5w-1 is met by a factor 1.4-4.7 (min sums 19/38/53/66 vs 9/14/14/14).
The last position is the tightest relative to w=... in (4,x): last bit min is 8 (not 4); first bit min 9 for annealed w=3. No position falls below 8, so c(j) = 5 (4 at the end) is supported with slack; the minimising instances are annealed/size-minimised circuits (small M), and for (8,3)/(5,3) the minimum shifts to the network sorters.

## Adaptive key choice
Not needed: the thresholds hold for EVERY key (worst key included) in every circuit (all 29/28/7/2 circuits; 0 violations out of 116/112/35/16 (circuit,key) pairs; min over circuits of the worst key's smallest per-bit kill = 8/8/11/16).

## Category split at the minimising instances (counts; zero entries omitted)
- (4,2) j=0 ks_anneal_4_2_best_11 key0 (kill 8): D1 1, D2 1, D4 2, D5 4. j=1 mm_BASE key0 (8): D1 1, D2 1, D4 2, D5 2, rc 1, rm 1.
- (4,3) j=0 mm_anneal_bit_loose key0 (9): D1 1, D2 1, D4 2, D5 4, rc 1. j=1 mm_anneal_layer_loose key3 (15): D1 1,D2 1,D3 1,D4 3,D5 2,rc 3,ra 1,rm 3. j=2 mm_BASE key0 (8): D1 1,D2 1,D4 2,D5 2,rc 1,rm 1.
- (5,3) j=0 ks_anneal_5_3_best_11 key0 (11): D1 1,D3 1,D4 2,D5 4,rc 2,rm 1. j=1 net-opt1_1 key4 (24): D1 1,D2 1,D3 1,D4 3,D5 2,rc 12,rm 4. j=2 best_11 key2 (12): D1 1,D3 1,D4 2,D5 2,rc 4,rm 2.
- (8,3) j=0 net_oem19 key0 (16): D1 1,D2 1,D3 1,D4 2,D5 3,rc 6,rm 2. j=1 key7 (25): D1 1,D2 1,D3 1,D4 4,D5 3,rc 10,ra 1,rm 4. j=2 key7 (22): D1 1,D2 1,D3 1,D4 3,D5 3,rc 8,ra 1,rm 4.
Minimum of each category over all instances: D1 = 1 always (the output min_j always becomes constant, as forced); D2, D3 can be 0 (a fan-in may be an atom or share a class); D4 >= 0 for w=2/3 on small cells (>=2 in (5,3), >=2-3 in (8,3)); D5 >= 2 in every cell (>=3 in (8,3)). The forced part D1+D2+D3+D4+D5 is typically 4-9 at the minimisers, i.e. D-categories alone give about 8 only when D4,D5 are at their 2,4 values; the remaining (rc, rm) are small at the small-cell minimisers, so the first-bit/last-bit kill of 8-9 is reached mostly by D1..D5 themselves: D1+D2+D4+D5 = 8 at (4,2) j=0 and (4,3) j=0 (9 with rc 1). Per-position guaranteed split in the data: D1=1, D2+D3>=1 in most instances, D4>=2, D5>=2..4 (see agg_out.txt for per-category minima), i.e. D1..D5 alone give >=5 in nearly every instance but not provably in all (D2,D3 can be 0).
Caveat: finite data (heuristic annealed circuits, (8,3) only two networks, sampled verification), evidence not proof.
