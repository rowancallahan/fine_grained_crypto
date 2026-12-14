# Non-comparison sorting tricks as verified B2 circuits

Sorting n w-bit keys (ascending, key 0 smallest, outputs n·w bits). Every circuit below is built by `tricks.py`,
simplified with `circ.simplify`, and checked with `circ.verify` (exhaustive when n·w ≤ 16, else 3000 random + 3000
structured inputs; `tricks.json` records which). All sizes are B2 gate counts **after simplify**. Cells whose estimate
exceeds ~200k gates are skipped (bucket at w = 16).
Checker = (n−1)(4w−3)+(n−2). LB = (4w−1)·⌈log₂ n!⌉. "net (Batcher, meas.)" is the built Batcher network (n = 6: a
12-comparator network, 0-1 verified) with the two-key sorter (2 gates at w=1, 9 at w=2, 7w−3 otherwise).
"net (best-known count × cmpx)" = best known comparator count (1,3,5,9,12,16,19,25,29,35,39,45,51,56,60 for n=2..16)
× cmpx cost; **formula only, not built** (I did not hardcode the n ≥ 9 networks), so it is a lower figure than anything I
verified for n ≥ 9. Bold = best trick and it beats both network columns.

## Tricks and cost formulas

| id | trick | cost (leading terms; fits to measured data) |
|---|---|---|
| (a) | comparator network, two-key sorter | #comparators·(7w−3); Batcher ≈ ¼ n log²n comparators |
| (b) | one-bit counting: adder tree + binary→unary (`sorter_1bit_best`) | w = 1 only, ≈ 5.4n (86 at n=16); w > 1: no analogue |
| (c) | LSD radix: w passes stable 1-bit partition; counting = one-hot prefix-ones / suffix-zeros counters (~4 gates per cell, n²); routing = selector matrix, out_p[r] = ⊕_i sel[i][p]·k_i[r] | ≈ n²(2w² + 3.7w) at n=16 (routing ≈ 2n²w per pass, all w bits move every pass) |
| (d) | bucket/counting over values: per key unary decode [k ≥ v] (≈2·2^w), per v a 1-bit counting sorter on the n indicators, output bit = ⊕ of thresholds (monotone-sequence parity) | (2^w−1)·(≈6n sorter + 2n decode) + 2n·2^w ≈ c_w·2^w·n, c_w ≈ 6.2, 8.1, 9.3, 9.9, 10.3 for w = 2..6 (slope n=64→128) |
| (e) | rank-and-route: n(n−1)/2 comparisons (4w−3 each), per-key thermometer of rank (1-bit sorter on n−1 bits), one-hot decode, selector routing | n(n−1)/2·(4w−3) + n·S₁(n−1) + n² + 2n²w ≈ 4n²w |
| (f) | MSB-first radix, oblivious: pass t partitions *within groups* (position-wise group-equality flags, counters reset at group boundaries); only bits ≥ t are routed (prefix bits are already fixed per position) | ≈ n²(w² + 5.5w) at n=16: half the routing of LSD |
| (g) | no further literature trick built; note (d) at w=1 is gate-for-gate (b) | – |

Beneš / other permutation-network routing was **not implemented**: the data path alone costs ≈ (2log₂n−1)(n/2)·4w gates
(n=16: 224w vs ≈ 512w for selectors), but the switch settings of a stable-partition permutation need a control
computation I did not build, so I cannot report a verified figure. Routing is reported separately below (raw, pre-simplify
counts at n=16; they include a few constant gates the simplifier removes):

| trick | w | total (simplified) | split (raw) |
|---|---|---|---|
| radix_lsd | 4 | 11696 | counting 3920 / routing 7936 |
| radix_lsd | 8 | 39264 | counting 7840 / routing 31744 |
| radix_lsd | 16 | 142016 | counting 15680 / routing 126976 |
| radix_msb | 4 | 9599 | counting 4730 / routing 4960 |
| radix_msb | 8 | 27447 | counting 9730 / routing 17856 |
| radix_msb | 16 | 86951 | counting 19730 / routing 67456 |
| rank_route | 4 | 4984 | compare 1680 / rank_decode 1504 / routing 1984 |
| rank_route | 8 | 8888 | compare 3600 / rank_decode 1504 / routing 3968 |
| rank_route | 16 | 16696 | compare 7440 / rank_decode 1504 / routing 7936 |

## Table

| w | n | LB (4w-1)⌈log₂n!⌉ | checker | net (Batcher, meas.) | net (best-known count × cmpx) | counting (b) | LSD radix (c) | MSB radix (f) | bucket (d) | rank-route (e) | best trick ÷ checker | best trick ÷ net(known) |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 1 | 2 | 3 | 1 | 2 | 2 | 2 | 2 | 2 | 2 | 3 | 2.0 (net) | 1.0 |
| 1 | 3 | 9 | 3 | 6 | 6 | 6 | 7 | 7 | 6 | 12 | 2.0 (net) | 1.0 |
| 1 | 4 | 15 | 5 | 10 | 10 | 10 | 18 | 18 | 10 | 29 | 2.0 (net) | 1.0 |
| 1 | 5 | 21 | 7 | 18 | 18 | **16** | 34 | 34 | **16** | 56 | 2.29 (count1) | 0.89 |
| 1 | 6 | 30 | 9 | 24 | 24 | **22** | 58 | 58 | **22** | 117 | 2.44 (count1) | 0.92 |
| 1 | 7 | 39 | 11 | 32 | 32 | **27** | 86 | 86 | **27** | 173 | 2.45 (count1) | 0.84 |
| 1 | 8 | 48 | 13 | 38 | 38 | **34** | 119 | 119 | **34** | 243 | 2.62 (count1) | 0.89 |
| 1 | 9 | 57 | 15 | 54 | 50 | **38** | 157 | 157 | **38** | 327 | 2.53 (count1) | 0.76 |
| 1 | 10 | 66 | 17 | 64 | 58 | **47** | 200 | 200 | **47** | 419 | 2.76 (count1) | 0.81 |
| 1 | 11 | 78 | 19 | 74 | 70 | **51** | 248 | 248 | **51** | 571 | 2.68 (count1) | 0.73 |
| 1 | 12 | 87 | 21 | 82 | 78 | **60** | 301 | 301 | **60** | 693 | 2.86 (count1) | 0.77 |
| 1 | 13 | 99 | 23 | 96 | 90 | **64** | 359 | 359 | **64** | 843 | 2.78 (count1) | 0.71 |
| 1 | 14 | 111 | 25 | 106 | 102 | **72** | 422 | 422 | **72** | 987 | 2.88 (count1) | 0.71 |
| 1 | 15 | 123 | 27 | 118 | 112 | **76** | 490 | 490 | **76** | 1169 | 2.81 (count1) | 0.68 |
| 1 | 16 | 135 | 29 | 126 | 120 | **86** | 563 | 563 | **86** | 1339 | 2.97 (count1) | 0.72 |
| 2 | 2 | 7 | 5 | 9 | 9 | – | 18 | 14 | 14 | 17 | 1.8 (net) | 1.56 |
| 2 | 3 | 21 | 11 | 27 | 27 | – | 66 | 47 | 30 | 54 | 2.45 (net) | 1.11 |
| 2 | 4 | 35 | 17 | 45 | 45 | – | 134 | 98 | 46 | 118 | 2.65 (net) | 1.02 |
| 2 | 5 | 49 | 23 | 81 | 81 | – | 232 | 169 | **68** | 205 | 2.96 (bucket) | 0.84 |
| 2 | 6 | 70 | 29 | 108 | 108 | – | 360 | 266 | **90** | 327 | 3.1 (bucket) | 0.83 |
| 2 | 7 | 91 | 35 | 144 | 144 | – | 514 | 380 | **109** | 476 | 3.11 (bucket) | 0.76 |
| 2 | 8 | 112 | 41 | 171 | 171 | – | 694 | 513 | **134** | 644 | 3.27 (bucket) | 0.78 |
| 2 | 9 | 133 | 47 | 252 | 225 | – | 1162 | 1103 | **150** | 855 | 3.19 (bucket) | 0.67 |
| 2 | 10 | 154 | 53 | 288 | 261 | – | 1452 | 1377 | **181** | 1065 | 3.42 (bucket) | 0.69 |
| 2 | 11 | 182 | 59 | 342 | 315 | – | 1774 | 1681 | **197** | 1353 | 3.34 (bucket) | 0.63 |
| 2 | 12 | 203 | 65 | 378 | 351 | – | 2128 | 2015 | **228** | 1614 | 3.51 (bucket) | 0.65 |
| 2 | 13 | 231 | 71 | 432 | 405 | – | 2514 | 2379 | **244** | 1963 | 3.44 (bucket) | 0.6 |
| 2 | 14 | 259 | 77 | 477 | 459 | – | 2932 | 2773 | **272** | 2275 | 3.53 (bucket) | 0.59 |
| 2 | 15 | 287 | 83 | 531 | 504 | – | 3382 | 3197 | **288** | 2670 | 3.47 (bucket) | 0.57 |
| 2 | 16 | 315 | 89 | 567 | 540 | – | 3864 | 3651 | **322** | 3032 | 3.62 (bucket) | 0.6 |
| 3 | 2 | 11 | 9 | 18 | 18 | – | 45 | 33 | 46 | 27 | 2.0 (net) | 1.5 |
| 3 | 3 | 33 | 19 | 54 | 54 | – | 144 | 107 | 90 | 81 | 2.84 (net) | 1.5 |
| 3 | 4 | 55 | 29 | 90 | 90 | – | 285 | 215 | 134 | 170 | 3.1 (net) | 1.49 |
| 3 | 5 | 77 | 39 | 162 | 162 | – | 483 | 364 | 192 | 290 | 4.15 (net) | 1.19 |
| 3 | 6 | 110 | 49 | 216 | 216 | – | 924 | 817 | 250 | 453 | 4.41 (net) | 1.16 |
| 3 | 7 | 143 | 59 | 288 | 288 | – | 1290 | 1139 | 301 | 651 | 4.88 (net) | 1.05 |
| 3 | 8 | 176 | 69 | 342 | 342 | – | 1716 | 1513 | 366 | 876 | 4.96 (net) | 1.07 |
| 3 | 9 | 209 | 79 | 504 | 450 | – | 2202 | 1939 | **410** | 1152 | 5.19 (bucket) | 0.91 |
| 3 | 10 | 242 | 89 | 576 | 522 | – | 2748 | 2417 | **489** | 1435 | 5.49 (bucket) | 0.94 |
| 3 | 11 | 286 | 99 | 684 | 630 | – | 3354 | 2947 | **533** | 1804 | 5.38 (bucket) | 0.85 |
| 3 | 12 | 319 | 109 | 756 | 702 | – | 4020 | 3529 | **612** | 2154 | 5.61 (bucket) | 0.87 |
| 3 | 13 | 363 | 119 | 864 | 810 | – | 4746 | 4163 | **656** | 2600 | 5.51 (bucket) | 0.81 |
| 3 | 14 | 407 | 129 | 954 | 918 | – | 5532 | 4849 | **728** | 3017 | 5.64 (bucket) | 0.79 |
| 3 | 15 | 451 | 139 | 1062 | 1008 | – | 6378 | 5587 | **772** | 3525 | 5.55 (bucket) | 0.77 |
| 3 | 16 | 495 | 149 | 1134 | 1080 | – | 7284 | 6377 | **858** | 4008 | 5.76 (bucket) | 0.79 |
| 4 | 2 | 15 | 13 | 25 | 25 | – | 84 | 58 | 118 | 37 | 1.92 (net) | 1.48 |
| 4 | 3 | 45 | 27 | 75 | 75 | – | 252 | 182 | 222 | 108 | 2.78 (net) | 1.44 |
| 4 | 4 | 75 | 41 | 125 | 125 | – | 492 | 360 | 326 | 222 | 3.05 (net) | 1.78 |
| 4 | 5 | 105 | 55 | 225 | 225 | – | 1004 | 832 | 460 | 375 | 4.09 (net) | 1.67 |
| 4 | 6 | 150 | 69 | 300 | 300 | – | 1496 | 1239 | 594 | 579 | 4.35 (net) | 1.93 |
| 4 | 7 | 195 | 83 | 400 | 400 | – | 2084 | 1724 | 713 | 826 | 4.82 (net) | 1.78 |
| 4 | 8 | 240 | 97 | 475 | 475 | – | 2768 | 2287 | 862 | 1108 | 4.9 (net) | 1.81 |
| 4 | 9 | 285 | 111 | 700 | 625 | – | 3548 | 2928 | 966 | 1449 | 5.63 (net) | 1.55 |
| 4 | 10 | 330 | 125 | 800 | 725 | – | 4424 | 3647 | 1145 | 1805 | 5.8 (net) | 1.58 |
| 4 | 11 | 390 | 139 | 950 | 875 | – | 5396 | 4444 | 1249 | 2255 | 6.29 (net) | 1.43 |
| 4 | 12 | 435 | 153 | 1050 | 975 | – | 6464 | 5319 | 1428 | 2694 | 6.37 (net) | 1.46 |
| 4 | 13 | 495 | 167 | 1200 | 1125 | – | 7628 | 6272 | 1532 | 3237 | 6.74 (net) | 1.36 |
| 4 | 14 | 555 | 181 | 1325 | 1275 | – | 8888 | 7303 | 1696 | 3759 | 7.04 (net) | 1.33 |
| 4 | 15 | 615 | 195 | 1475 | 1400 | – | 10244 | 8412 | 1800 | 4380 | 7.18 (net) | 1.29 |
| 4 | 16 | 675 | 209 | 1575 | 1500 | – | 11696 | 9599 | 1994 | 4984 | 7.18 (net) | 1.33 |
| 8 | 2 | 31 | 29 | 53 | 53 | – | 360 | 218 | 2486 | 77 | 1.83 (net) | 1.45 |
| 8 | 3 | 93 | 59 | 159 | 159 | – | 1096 | 758 | 4494 | 216 | 2.69 (net) | 1.36 |
| 8 | 4 | 155 | 89 | 265 | 265 | – | 2112 | 1479 | 6502 | 430 | 2.98 (net) | 1.62 |
| 8 | 5 | 217 | 119 | 477 | 477 | – | 3448 | 2422 | 9020 | 715 | 4.01 (net) | 1.5 |
| 8 | 6 | 310 | 149 | 636 | 636 | – | 5104 | 3587 | 11538 | 1083 | 4.27 (net) | 1.7 |
| 8 | 7 | 403 | 179 | 848 | 848 | – | 7080 | 4974 | 13801 | 1526 | 4.74 (net) | 1.8 |
| 8 | 8 | 496 | 209 | 1007 | 1007 | – | 9376 | 6583 | 16574 | 2036 | 4.82 (net) | 2.02 |
| 8 | 9 | 589 | 239 | 1484 | 1325 | – | 11992 | 8414 | 18582 | 2637 | 5.54 (net) | 1.99 |
| 8 | 10 | 682 | 269 | 1696 | 1537 | – | 14928 | 10467 | 21865 | 3285 | 5.71 (net) | 2.14 |
| 8 | 11 | 806 | 299 | 2014 | 1855 | – | 18184 | 12742 | 23873 | 4059 | 6.2 (net) | 2.19 |
| 8 | 12 | 899 | 329 | 2226 | 2067 | – | 21760 | 15239 | 27156 | 4854 | 6.28 (net) | 2.35 |
| 8 | 13 | 1023 | 359 | 2544 | 2385 | – | 25656 | 17958 | 29164 | 5785 | 6.64 (net) | 2.43 |
| 8 | 14 | 1147 | 389 | 2809 | 2703 | – | 29872 | 20899 | 32192 | 6727 | 6.95 (net) | 2.49 |
| 8 | 15 | 1271 | 419 | 3127 | 2968 | – | 34408 | 24062 | 34200 | 7800 | 7.08 (net) | 2.63 |
| 8 | 16 | 1395 | 449 | 3339 | 3180 | – | 39264 | 27447 | 37738 | 8888 | 7.08 (net) | 2.79 |
| 16 | 2 | 63 | 61 | 109 | 109 | – | 1616 | 970 | – | 157 | 1.79 (net) | 1.44 |
| 16 | 3 | 189 | 123 | 327 | 327 | – | 4112 | 2490 | – | 432 | 2.66 (net) | 1.32 |
| 16 | 4 | 315 | 185 | 545 | 545 | – | 7808 | 4775 | – | 846 | 2.95 (net) | 1.55 |
| 16 | 5 | 441 | 247 | 981 | 981 | – | 12656 | 7762 | – | 1395 | 3.97 (net) | 1.42 |
| 16 | 6 | 630 | 309 | 1308 | 1308 | – | 18656 | 11451 | – | 2091 | 4.23 (net) | 1.6 |
| 16 | 7 | 819 | 371 | 1744 | 1744 | – | 25808 | 15842 | – | 2926 | 4.7 (net) | 1.68 |
| 16 | 8 | 1008 | 433 | 2071 | 2071 | – | 34112 | 20935 | – | 3892 | 4.78 (net) | 1.88 |
| 16 | 9 | 1197 | 495 | 3052 | 2725 | – | 43568 | 26730 | – | 5013 | 5.51 (net) | 1.84 |
| 16 | 10 | 1386 | 557 | 3488 | 3161 | – | 54176 | 33227 | – | 6245 | 5.68 (net) | 1.98 |
| 16 | 11 | 1638 | 619 | 4142 | 3815 | – | 65936 | 40426 | – | 7667 | 6.16 (net) | 2.01 |
| 16 | 12 | 1827 | 681 | 4578 | 4251 | – | 78848 | 48327 | – | 9174 | 6.24 (net) | 2.16 |
| 16 | 13 | 2079 | 743 | 5232 | 4905 | – | 92912 | 56930 | – | 10881 | 6.6 (net) | 2.22 |
| 16 | 14 | 2331 | 805 | 5777 | 5559 | – | 108128 | 66235 | – | 12663 | 6.91 (net) | 2.28 |
| 16 | 15 | 2583 | 867 | 6431 | 6104 | – | 124496 | 76242 | – | 14640 | 7.04 (net) | 2.4 |
| 16 | 16 | 2835 | 929 | 6867 | 6540 | – | 142016 | 86951 | – | 16696 | 7.04 (net) | 2.55 |


## Extension: bucket sort beyond n = 16 (verified, random test, Batcher as baseline)

| n | w | bucket | Batcher×cmpx | LB | checker | bucket/LB | bucket/checker |
|---|---|---|---|---|---|---|---|
| 2 | 16 | 322 | 567 | 315 | 89 | 1.02 | 3.6 |
| 2 | 20 | 419 | 927 | 434 | 113 | 0.97 | 3.7 |
| 2 | 24 | 516 | 1188 | 560 | 137 | 0.92 | 3.8 |
| 2 | 32 | 710 | 1719 | 826 | 185 | 0.86 | 3.8 |
| 2 | 48 | 1104 | 3456 | 1421 | 281 | 0.78 | 3.9 |
| 2 | 64 | 1498 | 4887 | 2072 | 377 | 0.72 | 4.0 |
| 2 | 96 | 2292 | 9504 | 3493 | 569 | 0.66 | 4.0 |
| 2 | 128 | 3086 | 13239 | 5019 | 761 | 0.61 | 4.1 |
| 3 | 16 | 858 | 1134 | 495 | 149 | 1.73 | 5.8 |
| 3 | 20 | 1111 | 1854 | 682 | 189 | 1.63 | 5.9 |
| 3 | 24 | 1364 | 2376 | 880 | 229 | 1.55 | 6.0 |
| 3 | 32 | 1870 | 3438 | 1298 | 309 | 1.44 | 6.1 |
| 3 | 48 | 2896 | 6912 | 2233 | 469 | 1.30 | 6.2 |
| 3 | 64 | 3922 | 9774 | 3256 | 629 | 1.20 | 6.2 |
| 3 | 96 | 5988 | 19008 | 5489 | 949 | 1.09 | 6.3 |
| 3 | 128 | 8054 | 26478 | 7887 | 1269 | 1.02 | 6.3 |
| 4 | 16 | 1994 | 1575 | 675 | 209 | 2.95 | 9.5 |
| 4 | 20 | 2575 | 2575 | 930 | 265 | 2.77 | 9.7 |
| 4 | 24 | 3156 | 3300 | 1200 | 321 | 2.63 | 9.8 |
| 4 | 32 | 4318 | 4775 | 1770 | 433 | 2.44 | 10.0 |
| 4 | 48 | 6672 | 9600 | 3045 | 657 | 2.19 | 10.2 |
| 4 | 64 | 9026 | 13575 | 4440 | 881 | 2.03 | 10.2 |
| 4 | 96 | 13764 | 26400 | 7485 | 1329 | 1.84 | 10.4 |
| 4 | 128 | 18502 | 36775 | 10755 | 1777 | 1.72 | 10.4 |
| 5 | 16 | 4330 | 2016 | 855 | 269 | 5.06 | 16.1 |
| 5 | 20 | 5583 | 3296 | 1178 | 341 | 4.74 | 16.4 |
| 5 | 24 | 6836 | 4224 | 1520 | 413 | 4.50 | 16.6 |
| 5 | 32 | 9342 | 6112 | 2242 | 557 | 4.17 | 16.8 |
| 5 | 48 | 14416 | 12288 | 3857 | 845 | 3.74 | 17.1 |
| 5 | 64 | 19490 | 17376 | 5624 | 1133 | 3.47 | 17.2 |
| 5 | 96 | 29700 | 33792 | 9481 | 1709 | 3.13 | 17.4 |
| 5 | 128 | 39910 | 47072 | 13623 | 2285 | 2.93 | 17.5 |
| 6 | 16 | 9066 | 2457 | 1035 | 329 | 8.76 | 27.6 |
| 6 | 20 | 11679 | 4017 | 1426 | 417 | 8.19 | 28.0 |
| 6 | 24 | 14292 | 5148 | 1840 | 505 | 7.77 | 28.3 |
| 6 | 32 | 19518 | 7449 | 2714 | 681 | 7.19 | 28.7 |
| 6 | 48 | 30096 | 14976 | 4669 | 1033 | 6.45 | 29.1 |
| 6 | 64 | 40674 | 21177 | 6808 | 1385 | 5.97 | 29.4 |
| 6 | 96 | 61956 | 41184 | 11477 | 2089 | 5.40 | 29.7 |
| 6 | 128 | 83238 | 57369 | 16491 | 2793 | 5.05 | 29.8 |

## Reading

**Which w beat (4w−1)·⌈log₂ n!⌉?** (This is a bound for comparator networks, so tricks are not bound by it.)
- **w = 1:** counting (b) beats the best known network (86 vs 120 at n=16) and beats 2·⌈log₂ n!⌉ (the honest
  comparator bound at w=1, since a 1-bit comparator is 2 gates, not 3) for n ∈ {11, 13, 14, 15, 16}. It beats the printed
  3·⌈log₂ n!⌉ for every n ≤ 16.
- **w = 2:** bucket (d) beats the best known network from n=5 (0.84×) but not LB for n ≤ 16 (322 vs 315 at n=16, 1.02×).
  It crosses LB at n=20 (419 vs 434) and is 0.61× LB at n=128 (verified circuits).
- **w = 3:** bucket beats the best known network from n=9 (0.91×); crosses LB between n=128 (8054 vs 7887) and
  n=160 (10127 vs 10406); verified.
- **w = 4:** bucket beats Batcher only for n ≥ 24 and stays above LB (1.7× at n=128). Extrapolating its ≈148n slope
  against LB ≈ 15·n(log₂n−1.44), the crossing is near n ≈ 3000 (**extrapolation, not built**).
- **w ≥ 5 (all of 8, 16):** nothing beats LB. Bucket costs ∝ 2^w·n (w=6, n=128: 83k vs LB 16k). Rank-route (e) ≈ 4n²w
  is ≥ 5.9× LB already at n=16 (w=16: 16696 vs 2835) and grows linearly in n. Both radix sorts are Θ(n²w²)
  with selector routing, far worse. Batcher itself is 2.4× LB at (16,16).
- Summary for n ≤ 16: no trick beats LB for w ≥ 2; tricks beat the best-known-count network only for w=1 (n ≥ 5), w=2 (n ≥ 5), w=3 (n ≥ 9), all via (b)/(d).

**Does any trick get within a constant factor of the checker for w ≥ log₂ n?** No. Over all cells with w ≥ ⌈log₂ n⌉,
the best (trick or network) ÷ checker rises from 1.8 (n=2) to 7.2 (n=15/16, w=4/8/16). Batcher already has a
log²n·(7/4) ratio. At (16,16): net 7.4×(7.0× with best-known count), rank-route 18×, MSB radix 94×, LSD radix 153×,
bucket impossible (2^w). Rank-route's ratio grows ∝ n, radix ∝ n·w, bucket ∝ 2^w. The only places where a trick is within
a small constant of the checker are fixed small w with large n (bucket at w = 2: 4.1× the checker at n=128, w=3: 6.3×, w=4: 10×,
w=5: 17×, w=6: 30× — that constant doubles per bit of w, so it fails exactly when w ≥ log₂ n).

Caveats: LSD/MSB/rank-route use unoptimised counters (no SAT resynthesis); the same ideas with a smarter counter could
move constants but not the n²w scaling of selector routing. Verification is exhaustive only for n·w ≤ 16 (165 cells);
the other 285 built cells are random/structured tests.


## Regime table: n items into 2^w buckets

Regime A (2^w ≤ n, many keys per bucket): count per bucket value and write the counts out as sorted output —
bucket (d); radix (c)/(f) are the other A-type options. Regime B (2^w > n, buckets hold ≤ 1 key typically): rank
computation + routing — rank-route (e), parts = pairwise compares + rank thermometer/one-hot decode + selector routing
(raw, pre-simplify; total is simplified). Nothing new was built; this regroups the measured cells.

| w | n | regime | best A (count/bucket, radix) | which | B: rank-route total (compare+decode+route, raw) | net Batcher | net known×cmpx | best/net(known) |
|---|---|---|---|---|---|---|---|---|
| 1 | 2 | A (2^w ≤ n) | 2 | bucket | 3 (2+8+6) | 2 | 2 | 1.00 |
| 1 | 3 | A (2^w ≤ n) | 6 | bucket | 12 (6+21+15) | 6 | 6 | 1.00 |
| 1 | 4 | A (2^w ≤ n) | 10 | bucket | 29 (12+48+28) | 10 | 10 | 1.00 |
| 1 | 5 | A (2^w ≤ n) | 16 | bucket | 56 (20+85+45) | 18 | 18 | 0.89 |
| 1 | 6 | A (2^w ≤ n) | 22 | bucket | 117 (30+144+66) | 24 | 24 | 0.92 |
| 1 | 7 | A (2^w ≤ n) | 27 | bucket | 173 (42+217+91) | 32 | 32 | 0.84 |
| 1 | 8 | A (2^w ≤ n) | 34 | bucket | 243 (56+296+120) | 38 | 38 | 0.89 |
| 1 | 9 | A (2^w ≤ n) | 38 | bucket | 327 (72+405+153) | 54 | 50 | 0.76 |
| 1 | 10 | A (2^w ≤ n) | 47 | bucket | 419 (90+500+190) | 64 | 58 | 0.81 |
| 1 | 11 | A (2^w ≤ n) | 51 | bucket | 571 (110+660+231) | 74 | 70 | 0.73 |
| 1 | 12 | A (2^w ≤ n) | 60 | bucket | 693 (132+780+276) | 82 | 78 | 0.77 |
| 1 | 13 | A (2^w ≤ n) | 64 | bucket | 843 (156+975+325) | 96 | 90 | 0.71 |
| 1 | 14 | A (2^w ≤ n) | 72 | bucket | 987 (182+1120+378) | 106 | 102 | 0.71 |
| 1 | 15 | A (2^w ≤ n) | 76 | bucket | 1169 (210+1335+435) | 118 | 112 | 0.68 |
| 1 | 16 | A (2^w ≤ n) | 86 | bucket | 1339 (240+1504+496) | 126 | 120 | 0.72 |
| 2 | 2 | B (2^w > n) | 14 | bucket | 17 (6+8+12) | 9 | 9 | 1.56 |
| 2 | 3 | B (2^w > n) | 30 | bucket | 54 (18+21+30) | 27 | 27 | 1.11 |
| 2 | 4 | A (2^w ≤ n) | 46 | bucket | 118 (36+48+56) | 45 | 45 | 1.02 |
| 2 | 5 | A (2^w ≤ n) | 68 | bucket | 205 (60+85+90) | 81 | 81 | 0.84 |
| 2 | 6 | A (2^w ≤ n) | 90 | bucket | 327 (90+144+132) | 108 | 108 | 0.83 |
| 2 | 7 | A (2^w ≤ n) | 109 | bucket | 476 (126+217+182) | 144 | 144 | 0.76 |
| 2 | 8 | A (2^w ≤ n) | 134 | bucket | 644 (168+296+240) | 171 | 171 | 0.78 |
| 2 | 9 | A (2^w ≤ n) | 150 | bucket | 855 (216+405+306) | 252 | 225 | 0.67 |
| 2 | 10 | A (2^w ≤ n) | 181 | bucket | 1065 (270+500+380) | 288 | 261 | 0.69 |
| 2 | 11 | A (2^w ≤ n) | 197 | bucket | 1353 (330+660+462) | 342 | 315 | 0.63 |
| 2 | 12 | A (2^w ≤ n) | 228 | bucket | 1614 (396+780+552) | 378 | 351 | 0.65 |
| 2 | 13 | A (2^w ≤ n) | 244 | bucket | 1963 (468+975+650) | 432 | 405 | 0.60 |
| 2 | 14 | A (2^w ≤ n) | 272 | bucket | 2275 (546+1120+756) | 477 | 459 | 0.59 |
| 2 | 15 | A (2^w ≤ n) | 288 | bucket | 2670 (630+1335+870) | 531 | 504 | 0.57 |
| 2 | 16 | A (2^w ≤ n) | 322 | bucket | 3032 (720+1504+992) | 567 | 540 | 0.60 |
| 3 | 2 | B (2^w > n) | 33 | radix_msb | 27 (10+8+18) | 18 | 18 | 1.50 |
| 3 | 3 | B (2^w > n) | 90 | bucket | 81 (30+21+45) | 54 | 54 | 1.50 |
| 3 | 4 | B (2^w > n) | 134 | bucket | 170 (60+48+84) | 90 | 90 | 1.49 |
| 3 | 5 | B (2^w > n) | 192 | bucket | 290 (100+85+135) | 162 | 162 | 1.19 |
| 3 | 6 | B (2^w > n) | 250 | bucket | 453 (150+144+198) | 216 | 216 | 1.16 |
| 3 | 7 | B (2^w > n) | 301 | bucket | 651 (210+217+273) | 288 | 288 | 1.05 |
| 3 | 8 | A (2^w ≤ n) | 366 | bucket | 876 (280+296+360) | 342 | 342 | 1.07 |
| 3 | 9 | A (2^w ≤ n) | 410 | bucket | 1152 (360+405+459) | 504 | 450 | 0.91 |
| 3 | 10 | A (2^w ≤ n) | 489 | bucket | 1435 (450+500+570) | 576 | 522 | 0.94 |
| 3 | 11 | A (2^w ≤ n) | 533 | bucket | 1804 (550+660+693) | 684 | 630 | 0.85 |
| 3 | 12 | A (2^w ≤ n) | 612 | bucket | 2154 (660+780+828) | 756 | 702 | 0.87 |
| 3 | 13 | A (2^w ≤ n) | 656 | bucket | 2600 (780+975+975) | 864 | 810 | 0.81 |
| 3 | 14 | A (2^w ≤ n) | 728 | bucket | 3017 (910+1120+1134) | 954 | 918 | 0.79 |
| 3 | 15 | A (2^w ≤ n) | 772 | bucket | 3525 (1050+1335+1305) | 1062 | 1008 | 0.77 |
| 3 | 16 | A (2^w ≤ n) | 858 | bucket | 4008 (1200+1504+1488) | 1134 | 1080 | 0.79 |
| 4 | 2 | B (2^w > n) | 58 | radix_msb | 37 (14+8+24) | 25 | 25 | 1.48 |
| 4 | 3 | B (2^w > n) | 182 | radix_msb | 108 (42+21+60) | 75 | 75 | 1.44 |
| 4 | 4 | B (2^w > n) | 326 | bucket | 222 (84+48+112) | 125 | 125 | 1.78 |
| 4 | 5 | B (2^w > n) | 460 | bucket | 375 (140+85+180) | 225 | 225 | 1.67 |
| 4 | 6 | B (2^w > n) | 594 | bucket | 579 (210+144+264) | 300 | 300 | 1.93 |
| 4 | 7 | B (2^w > n) | 713 | bucket | 826 (294+217+364) | 400 | 400 | 1.78 |
| 4 | 8 | B (2^w > n) | 862 | bucket | 1108 (392+296+480) | 475 | 475 | 1.81 |
| 4 | 9 | B (2^w > n) | 966 | bucket | 1449 (504+405+612) | 700 | 625 | 1.55 |
| 4 | 10 | B (2^w > n) | 1145 | bucket | 1805 (630+500+760) | 800 | 725 | 1.58 |
| 4 | 11 | B (2^w > n) | 1249 | bucket | 2255 (770+660+924) | 950 | 875 | 1.43 |
| 4 | 12 | B (2^w > n) | 1428 | bucket | 2694 (924+780+1104) | 1050 | 975 | 1.46 |
| 4 | 13 | B (2^w > n) | 1532 | bucket | 3237 (1092+975+1300) | 1200 | 1125 | 1.36 |
| 4 | 14 | B (2^w > n) | 1696 | bucket | 3759 (1274+1120+1512) | 1325 | 1275 | 1.33 |
| 4 | 15 | B (2^w > n) | 1800 | bucket | 4380 (1470+1335+1740) | 1475 | 1400 | 1.29 |
| 4 | 16 | A (2^w ≤ n) | 1994 | bucket | 4984 (1680+1504+1984) | 1575 | 1500 | 1.33 |
| 8 | 2 | B (2^w > n) | 218 | radix_msb | 77 (30+8+48) | 53 | 53 | 1.45 |
| 8 | 3 | B (2^w > n) | 758 | radix_msb | 216 (90+21+120) | 159 | 159 | 1.36 |
| 8 | 4 | B (2^w > n) | 1479 | radix_msb | 430 (180+48+224) | 265 | 265 | 1.62 |
| 8 | 5 | B (2^w > n) | 2422 | radix_msb | 715 (300+85+360) | 477 | 477 | 1.50 |
| 8 | 6 | B (2^w > n) | 3587 | radix_msb | 1083 (450+144+528) | 636 | 636 | 1.70 |
| 8 | 7 | B (2^w > n) | 4974 | radix_msb | 1526 (630+217+728) | 848 | 848 | 1.80 |
| 8 | 8 | B (2^w > n) | 6583 | radix_msb | 2036 (840+296+960) | 1007 | 1007 | 2.02 |
| 8 | 9 | B (2^w > n) | 8414 | radix_msb | 2637 (1080+405+1224) | 1484 | 1325 | 1.99 |
| 8 | 10 | B (2^w > n) | 10467 | radix_msb | 3285 (1350+500+1520) | 1696 | 1537 | 2.14 |
| 8 | 11 | B (2^w > n) | 12742 | radix_msb | 4059 (1650+660+1848) | 2014 | 1855 | 2.19 |
| 8 | 12 | B (2^w > n) | 15239 | radix_msb | 4854 (1980+780+2208) | 2226 | 2067 | 2.35 |
| 8 | 13 | B (2^w > n) | 17958 | radix_msb | 5785 (2340+975+2600) | 2544 | 2385 | 2.43 |
| 8 | 14 | B (2^w > n) | 20899 | radix_msb | 6727 (2730+1120+3024) | 2809 | 2703 | 2.49 |
| 8 | 15 | B (2^w > n) | 24062 | radix_msb | 7800 (3150+1335+3480) | 3127 | 2968 | 2.63 |
| 8 | 16 | B (2^w > n) | 27447 | radix_msb | 8888 (3600+1504+3968) | 3339 | 3180 | 2.79 |
| 16 | 2 | B (2^w > n) | 970 | radix_msb | 157 (62+8+96) | 109 | 109 | 1.44 |
| 16 | 3 | B (2^w > n) | 2490 | radix_msb | 432 (186+21+240) | 327 | 327 | 1.32 |
| 16 | 4 | B (2^w > n) | 4775 | radix_msb | 846 (372+48+448) | 545 | 545 | 1.55 |
| 16 | 5 | B (2^w > n) | 7762 | radix_msb | 1395 (620+85+720) | 981 | 981 | 1.42 |
| 16 | 6 | B (2^w > n) | 11451 | radix_msb | 2091 (930+144+1056) | 1308 | 1308 | 1.60 |
| 16 | 7 | B (2^w > n) | 15842 | radix_msb | 2926 (1302+217+1456) | 1744 | 1744 | 1.68 |
| 16 | 8 | B (2^w > n) | 20935 | radix_msb | 3892 (1736+296+1920) | 2071 | 2071 | 1.88 |
| 16 | 9 | B (2^w > n) | 26730 | radix_msb | 5013 (2232+405+2448) | 3052 | 2725 | 1.84 |
| 16 | 10 | B (2^w > n) | 33227 | radix_msb | 6245 (2790+500+3040) | 3488 | 3161 | 1.98 |
| 16 | 11 | B (2^w > n) | 40426 | radix_msb | 7667 (3410+660+3696) | 4142 | 3815 | 2.01 |
| 16 | 12 | B (2^w > n) | 48327 | radix_msb | 9174 (4092+780+4416) | 4578 | 4251 | 2.16 |
| 16 | 13 | B (2^w > n) | 56930 | radix_msb | 10881 (4836+975+5200) | 5232 | 4905 | 2.22 |
| 16 | 14 | B (2^w > n) | 66235 | radix_msb | 12663 (5642+1120+6048) | 5777 | 5559 | 2.28 |
| 16 | 15 | B (2^w > n) | 76242 | radix_msb | 14640 (6510+1335+6960) | 6431 | 6104 | 2.40 |
| 16 | 16 | B (2^w > n) | 86951 | radix_msb | 16696 (7440+1504+7936) | 6867 | 6540 | 2.55 |

Reading: in regime A the counting/bucket trick wins outright (w=1: 0.68–1.0× the best-known network; w=2, n ≥ 5:
0.57–0.84×; w=3, n ≥ 9: 0.77–0.91×; w=4 at n=16 it is 1.33× — regime A at w=4 only starts at n=16 and bucket's 2^w factor
already loses). Radix never wins in A. In regime B rank-route is the best trick but loses to the network once w ≥ 4 or so:
1.3–2.8× the best-known network at w ≥ 8 and growing with n (rank-route ≈ 4n²w vs network ≈ 7w·n log²n/4). Routing is
about half of rank-route's cost and compare about 45%, so cheaper rank computation alone cannot close the gap: a ≥ 2n²w
routing term remains.
