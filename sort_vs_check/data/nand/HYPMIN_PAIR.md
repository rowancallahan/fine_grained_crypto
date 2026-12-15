# HYPMIN pair: top bit of TWO keys := 0 at once (w = 1)

Scripts: `hypmin/hypmin2.py` (strict objective), `hypmin/pairrun.py`, `hypmin/scan.py pair n hyp Kmax tmo`; outputs `hypmin/scan_pair_*.txt`,
`hypmin/pair_*.txt`. Model: variables x, x', y_1..y_n (bit0,bit1 = x,x'), restriction x = x' = 0. Strict deaths = members whose image is an
atom (constant or some y_t); merges are NOT counted. Required members: sorter outputs on the n+2 bits, hyp `min2` = min (T_{n+2}) and
second min (T_{n+1}) (both die to 0 -- the PerBit-style analogue for both outputs), `min3` adds T_n, `all` all ranks.

## (b) Abstract families: strict deaths, n = 2 (4 variables)
| hyp | min strict deaths found (K) | feasibility |
|---|---|---|
| `min` (T_4 only) | 5 (K=15..18) | |
| `min2` | **7 at K=12, 6 at K=13, 6 at K=14, 6 at K=15**; "<= 5" UNSAT K=13,14 (K=15 timeout) | none for K<=11 |
| `min3` | - | UNSAT K<=12 (K=13 timeout) |
| `all` | - | UNSAT K<=13 (K=14 timeout) |
n = 3, `min2`: no family for K<=13 (timeout K=12..14); no value.
Extremal n=2 `min2` family (K=13, 6 deaths): 1111111111110000, 1010101010101111, 0101010101011111, 1111111111111010, 1111111110100000,
1111101011110000, 0000010101011111, 1111111011101100, 0000000100010111, 1111101110110011, 0000010001001101, 1111111111111110, 0000000000000001
(point p: bit0 = x, bit1 = x', bit t+1 = y_t).
Answer: yes -- an abstract family satisfying only "min and second-min output are members" has <= 9 strict deaths (6 found, proved minimal
at K=13,14), so those hypotheses alone do not give the pair target 10. With the rank-3 output (`min3`) or all ranks no family exists in the
searched range, so they remain untested; the full hypothesis cannot be shown >= 10 by this search (K too small to be feasible).

## (a) ce2/ce3 synthetic families
Not done: the ce2/ce3 generators (data/nand/inverter) are hard-wired to the single-key 3/4-variable setting (random pools, one key t); extending
to two keys needs a rewrite of their selector construction. Left open.
