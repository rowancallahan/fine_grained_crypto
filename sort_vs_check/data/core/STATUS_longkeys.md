# STATUS: long-key data, three-key sorter (k2 lead) — 2026-12-20

Tools are in `data/longkeys/`:
- `long.py`: peel and span measures;
- `gadgets.py`: exact synthesis of level gadgets;
- `rs.py`: local resynthesis.

Raw outputs: `long_{8,16,32,64}.json`, `long_16_rs.json`, `rs_*.log`, `g12_13.log`, `g123_20.log`.

## Circuits

| w | size | source |
|---|---|---|
| 8 / 16 / 32 | 156 / 324 / 660 = 21w − 12 | stored `data/machine/circuits/sort_3_w.json` |
| 64 | 1338 = 21w − 6 | `programs.sorter_from_network` + `simplify`; no stored file. The −6 vs −12 gap is a top-level edge effect only. |
| 16 | **323 = 21w − 13** | new best at (3,16): resynthesis of the stored 324 (`rs_3_16.json`, verified by `resynth`). The saving is at the top level; the slope is unchanged. |

## Method

- **Gate class** = a distinct non-constant gate function up to complement that is not equal to an input literal.
- Functions are compared on M = 8192 structured samples: the keys share random-length MSB prefixes, with roles permuted, so all 13 order types and every deciding level occur.
- The sample counts can only under-count classes (two functions agreeing on every sample get merged). The counts at the full circuit equal the gate counts exactly.

## (a) Peel: classes killed per level

Levels are tied (all three bits = 0, or all = 1) one at a time after the higher levels (top peel) or lower levels (bottom peel) are already tied.

| circuit | middle levels (top0 / top1 / bottom0 / bottom1) | ends |
|---|---|---|
| every circuit above, w = 8..64 | **exactly 21 at every middle level, in all four peels** | top: 18, 12; bottom: 15/18 first, 12–15 last |
| checker `checker_ripple(3,16)`, 123 gates = 8w − 5 | **exactly 8 at every level** | last 3 |

## (b) Span

| w | gates on > 1 level (structural cone) | single-level gates | gates that are functions of the full order type of (a,b,c) |
|---|---|---|---|
| 8 | 131 | 25 | 0 |
| 16 | 283 | 41 | 0 |
| 32 | 587 | 73 | 0 |
| 64 (generated) | 1273 | 65 | 3 (the three swap controls) |

- **Single-level gates:** 2w + 9 in the stored circuits, essentially only the level XORs.
- **Order-type functions:** the stored circuits fold each comparator's top-level compare into its swap, so no wire equals a whole-key comparison. The generated circuit has exactly the three swap controls.
- **Consequence:** in all circuits, every non-XOR gate depends on several levels through the carry or swap control.

## (c) Middle-level gadgets

The level-local interface: carries r_k and swap controls s_k are free inputs. UNSAT at size s implies UNSAT below (pad with dead gates), so one call per size suffices.

| gadget | inputs → outputs | standard | result |
|---|---|---|---|
| one comparator level, g1 | a, b, r, s → r′, a′, b′ | 7 | **exactly 7** (6 UNSAT in 0.1 s; 7 SAT) |
| two chained comparators, g12 | 7 → 5 | 14 | size 13: TIMEOUT after 3600 s (open) |
| all three comparators of one level, g123 | 9 → 6 | 21 | size 20: see the final line below |

**Random-window resynthesis** (windows ≤ 10–12 gates, ≤ 8 inputs, exact on all window-input patterns, 60 min each):
- w = 8: no gain (156).
- w = 16: 324 → 323, at the top level only.
- No middle-level improvement was found, and no circuit with slope below 21 was found.

## Answer to the question

- **Empirically, yes.** Every sorter circuit I can produce costs 21 per middle level, by every measure:
  - gates per level;
  - classes killed by a tie (top or bottom peel, value 0 or 1);
  - the exact single-comparator gadget (7 × 3).
  
  The checker costs 8 per level by the same peel measure.
- **The quantity that stays ≥ 9 per level in every circuit produced:** the number of classes killed when one middle level is tied after its neighbours are already tied. It is 21 in all sorters here and 8 in the checker.
- **Provably, no.** The only proved per-level bound is 7 (`widthStep_three_seven`: a tie kills ≥ 7 classes). Raising it to ≥ 9 would give sorter ≥ 9w − O(1) > 8w − 5, which is exactly a strict separation for all large w. The data give no handle on why a tie must kill 9.
- **Not done:**
  - no non-comparator-network construction at large w (a rank-based design with the parity trick counts 12 + 11 = 23 per level, which is worse);
  - g12 at size 13 is undecided.
