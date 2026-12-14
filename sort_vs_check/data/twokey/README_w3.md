# w=3 attempt to refute "some valid menu item always kills >= 5" (n=2)

Branches `origin/lead/k8-column` and `origin/lead/machine-motif` do NOT exist on origin (ls-remote: only keyfix-notes, lead/two-key, main), so no circuits from them were evaluated.

## SAT (adv_sat.py 3 s B all; kills <= B under all 29 valid menu items, all gate classes distinct)
* s=11, s=12, B=4: TIMEOUT (115 s each, unknown). s=13 (B=4, all items and Z only): no answer in 60-115 s (unknown). The encoding (64 rows) is far out of reach beyond s~12;
  sort(2,3) itself has no known circuit below 18 gates, so SAT says nothing useful at w=3 (w=2 results in README.md are the only exact ones).

## Simulated annealing (ls.py: genome = s gates, outputs = any wire whose class equals a target; cost 1000*missing targets + 30*max kill + mean kill; 150-200k evals, ~0.5 ms/eval)
Starts: ripple (19 gates, max kill 7), prefix (max 8), padded with random gates to s = 19,21,24,26,28,30,40; also random start (s=30: never reaches a sorter).
| w | items | s tried | smallest max-kill |
|---|---|---|---|
| 3 | all 29 | 19,21,24,26,30,40 (several temps/seeds) | **7** (N0 = 17-18 classes; the SA also reaches 7 where ripple has 7) |
| 3 | Z only (6 items) | 19,24,28 | **7** |
| 3 | Z,EQx | 21 (prefix) | 8 |
| 3 | D,Dn only | 22 | **4** (so the duplication items alone CAN be held at 4) |
| 4 | all 51 / Z only | 26, 34 | 7 / 7 (prefix start 8) |
Result: no circuit with max menu kill <= 6 was found, so neither "<= 4" nor "<= 5" refutation; the search cannot reach big masked families (N in the hundreds), only compact ones.

## Structure of the minimising family (ls_w3_s24_ripple.out, N=17, max 7 at Z1=0/1, EQ1=b0/b2/a2, EQ2=a1/b1)
Under Z1 (the middle layer) seven classes die, all to *trivial*: t1 = a1 xor b1 (becomes const), the 2-variable gates over {a1,a2} (becomes +-a2),
two 3-variable gates over {a1,a2,b1}, and three 4-variable gates over {a0,a1,b0,b1} (the prefix/carry gate and the two layer-1 output classes min_1, max_1, which become const).
I.e. kills = (2 output classes of layer j) + (gates that combine layer-j bits with at most one other variable, e.g. the equality bit and carry) + (carry-chain gates through layer j).
D/Dn items are cheap to defend (4) because duplication a_j:=a_k keeps everything alive except the duplicated pair; constants/equalities Z, EQ kill the layer's equality bit and chain.
