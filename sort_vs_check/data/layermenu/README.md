# Layer menu (n keys, width w' = w+1): how small can max-kill be?

Setting: SL family over n*w' variables (var i*w'+j = bit j of key i, j=0 MSB), N = distinct classes up to complement among non-trivial members
(trivial = const, +-variable). kills(rho) = N(F) - N(F|rho), trivial set of F|rho = const and +-images of all variables.
Question: min over families of max over the menu of kills, vs 4(n-1) (= 8 for n=3, 12 for n=4).

## Menu (`lm.py: make_items`, every item brute-force verified by `valid_item`)
Item rho on layer j leaves exact sorter outputs of the w'-1 kept layers (sort of full keys, restricted to kept layers = sort of kept values, as functions of the residual variables). Candidates were generated, then filtered by brute force.
* Z(j,c): all n bits of layer j := c.  * EQx(j): all n bits := one common fresh variable u.  * EQv(j,+-x): all n bits := (+-) an existing variable x of another layer (all valid).
* D(j<-k) / Dn(j<-k): bit j of every key := (not) bit k of the same key. Only the brute-force-valid ones are kept (k<j, or k=j+1; k>j+1 fails, as in twokey).
Sizes: (3,2) 21 items, (3,3) 53, (4,2) 25, (4,3) 65.  Z kills are cross-checked against the independent `keyfix/verify_sl.py` (`xcheck.py`: agree).

## Results (max-kill over Z items only / over full menu [argmax item]); 4(n-1) = 8 (n=3), 12 (n=4)
| family | (3,2) N | Z | menu | (3,3) N | Z | menu | (4,2) N | Z | menu | (4,3) N | Z | menu |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| network, ripple xor-swap (standard net) | 36 | 24 | 24 | 57 | 21 | 21 [Z2=1] | 60 | 40 | 40 | 95 | 35 | 35 [Z2=1] |
| network, ripple mux-swap | 54 | 42 | 42 | 84 | 30 | 30 | 90 | 70 | 70 | 140 | 50 | 50 |
| network, prefix-scan gt + xor-swap (best natural, best net over all 900+ nets x 4 styles) | 33 | 21 | **21** [Z1=1] | 57 | 24 | 24 | 55 | 35 | **35** [Z1=1] | 95 | 40 | 40 |
| best natural over all nets/styles (`run_natural.out`) | 33 | 21 | 21 | 57 | 21 | 21 | 55 | 35 | 35 | 95 | 35 | 35 |
| rank sort (shared pairwise comparison, unary position counters, AND-OR select) | 57 | 40 | 40 | 84 | 27 | 27 | 124 | 80 | 80 | 176 | 52 | 52 |
| best natural + 2/5/10 random redundant gates (15 seeds) | | | 21->23 / 26 / 30 max (min 21,23,26) | | | min 22,23,26 | | | min 36,38,40 | | | min 36,38,39 |
| standard xor net + 3/8 random redundant gates | | | 25-27 / 29-32 | | | 22-24 / 25-29 | | | 42-43 / 44-48 | | | 37-38 / 39-42 |
| existing keyfix `plain_*` | 33 | 21 | 21 | 54 | 21 | 21 | 55 | 35 | 35 | - | - | - |
| existing masked `adv_3_2_0/1/3`, `adv_3_3_0`, `adv_4_2_0` (single-key masks) | 318-337 | 279-295 | 279-295 | 695 | 342 | 342 | 759 | 605 | 605 | - | - | - |
| existing `gen_*_1000_*` (chain mask, no budget) | 863-1078 | 745-956 | 745-957 | 1580 | 103 | 142 [EQ1=~x0.2] | 1762 | 405 | 495 [D1<-0] | - | - | - |
| blockzero `bz_3_3_{1,2}`, `bz_4_3_1` (top layer masked) | - | - | - | 638/639 | 382/405 | 382/405 | - | - | - | 1142 | 708 | 708 [Z2=0] |
| masked builders with per-item accounting (`lmadv.py`, caps 0..64) | FAIL | | | FAIL | | | FAIL | | | FAIL | | |
| masked builders, no accounting, (3,2) only | chain 369 / top 564 | 295 / 483 | 299 / 483 | | | | | | | | | |
| **local search** from best natural (`localsearch.py`, 600 s/cell, verified from scratch) | 30 | 18 | **18** [Z1=1] | 55 | 21 | 21 | 55 | 35 | 35 | 93 | 35 | 35 |

Notes
* Natural networks: every comparator contributes exactly 7 (xor-ripple/prefix) under the worst Z item, so max-kill = 7 x #comparators (21 for n=3, 35 for n=4) = 2.6x / 2.9x of 4(n-1); the same 7 as the n=2 two-key result. Z attains the max in every row except gen_* (EQv/D). Weakest items are Dn (min over menu 9-36).
* No natural family, no random non-minimal variant (never below its base), no smarter construction (rank sort, prefix scan) is below 4(n-1). Overall best: 18 at (3,2) (local search, N=30, > 2x 4(n-1)=8), 21 at (3,3), 35 at (4,2) and (4,3).
* bz_4_3_1: zeroing layer 0 kills exactly 8 = 2n (Z0=0), 31 for Z0=1; other layers 646-708 (Z); full menu max 708. bz_3_3: layer 0 Z0=0 kills 6 = 2n, Z0=1 27; layers 1,2 up to 405.
* Adversaries (`lmadv.py`, adapts keyfix/gen.py chain masks and blockzero top-layer masks with per-item accounting, cap in {0,8,16,32,64} loss per item for intermediate classes, outputs exempt, 8 seeds x 4 cells x 2 modes): **0 successful builds** ('mand failed' / 'mxor failed' every time; 39+ of the 40 batches see no build; `run_adv.out`). Without accounting they build (369-564 classes at (3,2)) but are destroyed by layer zeroing (max-kill 299 / 483). blockzero sorter.py itself builds only at (3,3) (seeds 1,2) here; (3,2),(4,2) fail for seeds 1-8.
* Local search (`localsearch.py`): states = SL-closed class sets with sorter outputs fixed; moves add class op(a,b) / remove a class whose removal keeps all others derivable (re-derivation = gate rewrite); energy sum kills^4; the returned circuit is rebuilt and re-verified (exact sort, kills from scratch) by `lm.Ctx.report`. (3,2): 21 -> 18 (40 s hot run, `ls_3_2_s0.json`; 19 in the 600 s runs); no improvement at the other cells in 600 s (hot TEMP0=0.3 and cold 0.03 runs, `ls_*_hot.out`, `ls_*_cold.out`); N drifts up (neutral adds), which does not help.

## Verdict
No family has max-kill < 4(n-1) in any of the four cells. Best found: (3,2) 18 (8 target), (3,3) 21, (4,2) 35 (12), (4,3) 35. Max over Z items alone equals the menu max in all natural families (Z is the binding item type).

## Files
`lm.py` menu, evaluation, network/rank/prefix constructors; `run_natural.py/.out`; `run_existing.py/.out`; `run_bz.py/.out`; `lmadv.py`, `run_adv.sh/.out`; `localsearch.py`, `ls_*`; `xcheck.py`; `best_*.json` (best natural circuits), `bzfam/` (blockzero builds). Reused (not modified): `../keyfix`, `../twokey`, `../blockzero`.
