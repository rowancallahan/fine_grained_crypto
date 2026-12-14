# Split patterns for the layer menu

Extension of `../README.md` (menu `lm.py`). Cells are (n, wp) with wp = w+1, as in `../README.md`: (3,2) means n=3 keys, wp=2 layers.

## Items
For layer j and pattern p in {0,1}^n that is not constant, fix bit j of key i to p_i (all 2^n - 2 non-constant patterns per layer).
Constant p are the old Z items, so they are not repeated. `split.py` builds them and keeps only the valid ones.

Validity, brute force over all residual assignments (no circuit used):
* j = 0 (top layer): the kept-bit outputs must equal `sort(keys with p_i=0) ++ sort(keys with p_i=1)`, i.e. two independent sorters (first m outputs, then the rest). This check is never false: fixing the top bit makes the full sort two-group sorted automatically. All patterns pass.
* j > 0: the kept-bit outputs must equal the sort of the kept-bit values of the residual keys (`lm.valid_item`).

Kill for a family circuit c: kill = N(c) - N(residual); so N(residual) = N(c) - kill.

## Valid split patterns
| cell | layer 0 (top) | layer 1 | layer 2 | total valid |
|---|---|---|---|---|
| (3,2) | 6/6 | 6/6 | - | 12 |
| (3,3) | 6/6 | 0/6 (all invalid) | 6/6 | 12 |
| (4,2) | 14/14 | 14/14 | - | 28 |

Valid lower-layer patterns: (3,2) layer 1 = all six; (3,3) layer 2 = all six; (4,2) layer 1 = all fourteen. (3,3) layer 1 has no valid pattern.

## Results
Families: `best_*`, `bestZ_*`, `ls_*_s*` (existing json circuits), and natural circuits rebuilt by `lm.py`: standard 3/4-key network (`kf.NETS`) with xor, mux and prefix-gt styles, and rank sort (ripple and prefix).

(a) old max = max kill over the old menu (Z/EQ/D items). (b) combined = max over old menu plus valid split patterns. (c) argmax split pattern, with N(residual) and kill.

**(3,2)**
| family | N | (a) | (b) | (c) pattern, N(res), kill |
|---|---|---|---|---|
| best_3_2 | 33 | 21 | 27 | S0=110, 6, 27 |
| bestZ_3_2 | 33 | 21 | 27 | S0=110, 6, 27 |
| ls_3_2_s0 | 30 | 18 | 24 | S0=110, 6, 24 |
| ls_3_2_s1 | 31 | 19 | 24 | S0=110, 7, 24 |
| ls_3_2_s2 | 38 | 19 | 31 | S0=110, 7, 31 |
| nat std xor | 36 | 24 | 30 | S0=001, 6, 30 |
| nat std mux | 54 | 42 | 48 | S0=001, 6, 48 |
| nat std prefix-gt xor | 33 | 21 | 27 | S0=001, 6, 27 |
| nat rank ripple | 57 | 40 | 49 | S0=001, 8, 49 |
| nat rank prefix | 57 | 40 | 49 | S0=001, 8, 49 |

**(3,3)**
| family | N | (a) | (b) | (c) pattern, N(res), kill |
|---|---|---|---|---|
| best_3_3 | 57 | 21 | 35 | S0=110, 22, 35 |
| bestZ_3_3 | 57 | 21 | 35 | S0=110, 22, 35 |
| ls_3_3_s1 | 81 | 21 | 44 | S0=010, 37, 44 |
| ls_3_3_s2 | 55 | 21 | 32 | S0=110, 23, 32 |
| nat std xor | 57 | 21 | 37 | S0=001, 20, 37 |
| nat std mux | 84 | 30 | 58 | S0=001, 26, 58 |
| nat std prefix-gt xor | 57 | 24 | 41 | S0=001, 16, 41 |
| nat rank ripple | 84 | 27 | 54 | S0=001, 30, 54 |
| nat rank prefix | 87 | 30 | 61 | S0=001, 26, 61 |

**(4,2)**
| family | N | (a) | (b) | (c) pattern, N(res), kill |
|---|---|---|---|---|
| best_4_2 | 55 | 35 | 41 | S0=0011, 14, 41 |
| bestZ_4_2 | 55 | 35 | 41 | S0=0011, 14, 41 |
| ls_4_2_s1 | 61 | 35 | 45 | S0=0101, 16, 45 |
| ls_4_2_s2 | 55 | 35 | 41 | S0=0011, 14, 41 |
| nat std xor | 60 | 40 | 46 | S0=0011, 14, 46 |
| nat std mux | 90 | 70 | 76 | S0=0011, 14, 76 |
| nat std prefix-gt xor | 55 | 35 | 41 | S0=0011, 14, 41 |
| nat rank ripple | 124 | 80 | 108 | S0=0011, 16, 108 |
| nat rank prefix | 124 | 80 | 108 | S0=0011, 16, 108 |

## Findings
* Split patterns never lower the menu max. (b) >= (a) in every row. The argmax is always a top-layer split. Lower-layer splits stay below the top-layer maximum in every family, e.g. best_3_2 layer 1 max 20 vs top 27.
* Best family max over (b): (3,2) 24 (ls_3_2_s0, against 18 for (a)); (3,3) 32 (ls_3_3_s2, against 21); (4,2) 41 (best_4_2, ls_4_2_s2, nat prefix-gt, against 35). None reaches 4(n-1) = 8 / 8 / 12.
* For the top layer, the best split (2^n-2 patterns) typically has m = 1 or 2 keys on the 0 side: N(res) is small (6 to 8 at (3,2), 14 to 16 at (4,2)), and kill is large.
* The existing verdict in `../README.md` (no family below 4(n-1)) still holds with split patterns added.

## Files
`split.py`: builds the split items, checks validity (`valid_split`, `split_items`), reads the families (`families`) and prints the tables above (`python3 split.py`, under 1 s). Reuses `../lm.py` and `../../keyfix/kf.py`.
