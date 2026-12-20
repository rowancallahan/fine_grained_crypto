# Bottom-peel kill counts on the stored 3-key families

Data, not proofs. Script: `data/core/bottom_kill.py` (raw rows: `data/core/bottom_kill_results.jsonl`).

## Summary
1. 139 distinct stored 3-key families (n=3, w=2 or 3; 38 further files are byte-identical copies) were scanned: 121 are full sorters, 18 have no declared outputs.
2. Bottom kill (best of constants / +-wires for x,y,z) is never below 15; no family has bottom kill <= 7. The smallest are the 27-gate sorter (15), 26..30-gate sorters (18-21); w=3 sorters 18-27 small, hundreds on the big masked/lift ones.
3. No family is top-tight: the all-three-tops:=0 kill is >= 12 everywhere (min 12: `cell33/m3/ext_3_3_11.json`, `keyfix/isoadv_3_3_dce.json`). Single-top kills reach 2, but that is not the specified test.
4. KILL CONDITION (top kill <= 7 AND bottom kill <= 7): **no family satisfies it.** The bottom kills are far above 7, so the bottom peel is not the obstruction on any stored family.
5. Sanity: on all 121 full sorters the upper 3(w-1) outputs do not depend on the bottom bits and, after the best substitution, still sort the width-(w-1) prefixes on all inputs.

## What was searched
- Families: `cell33/**`, `isomask*/**`, plus `keyfix`, `keystep`, `layermenu`, `doubling`, `nand/keykill/out`, `machine/circuits/sort_3_{2,3}` (n=3, w in {2,3}; w<=3 so truth tables are 2^(3w) <= 512 bits). Skipped: `data/astra`, `data/external`, `data/twokey`, n!=3, other formats (`blockzero`, NAND-basis `machine/nand`).
- `data/chain27/`: contains no 3-key circuit file. Four8 (`v1_8_solution.txt`) is a 4-input 3-output function (t,a,b,c) with no three bottom inputs, so the peel is not applicable. The 27->20->13->6 tower (PIN27.md) is a hypothetical exact-27 argument, not stored circuits; its w=2 sorter ends are covered by the 27-gate `cell33/machine_sort_3_2.json`.
- Conventions (from `keyfix/kf.py`, confirmed: the loader's sorter check passes): variable = key*w + bit, bit 0 = TOP; wire -1 = constant 0; gate op = (f00,f01,f10,f11); outputs key-major MSB first. N counts every gate (dead or not), distinct nontrivial functions up to complement; trivial = constants and +-any input literal.
- Substitution: exactly the rules of the task. Sequential, all 6 orders of x,y,z; at each step b := 0, 1, u, ~u with u any input or gate of the current rewritten circuit whose syntactic input-cone excludes b (cones recomputed after each rewrite; already substituted inputs are not available). Candidates are deduplicated by (function, cone restricted to the remaining bottom variables), which loses nothing.
- **Exhaustive** (all orders, all candidates at all three levels) for circuits with <= 150 gates: column "exhaustive" (44 families). **Beam search** (width 40 per level and order, last variable exhaustive) for larger ones: column "beam". For beam rows the bottom kill is a LOWER bound on the true maximum (a witness substitution), shown with ">=". That is enough for the question asked, since a lower bound >= 8 refutes "bottom kill <= 7".
- Top kill: N(S) - N(S | the three top bits := 0), with the restricted functions counted over the remaining inputs. Top-tight = top kill <= 7. "min 1-top kill" is the smallest loss from fixing a single top bit to 0 or 1 (extra column).
- "consts only": best over the 8 constant assignments of x,y,z (assignment shown in x0,x1,x2 order). Wires beat constants in 30 rows.

## Table

| file | w | gates | N | sorter | top kill (3 tops:=0) | min 1-top kill | top-tight | bottom kill | consts only | search | best substitution |
|---|---|---|---|---|---|---|---|---|---|---|---|
| cell33/circuits/hls_3_2_top_s3.json | 2 | 30 | 30 | yes | 17 | 7 | no | 19 | 19 (111) | exhaustive | x0.1:=1; x1.1:=1; x2.1:=1 |
| cell33/h4_iso.json (+1 identical copies) | 2 | 94 | 82 | yes | 75 | 22 | no | 68 | 68 (000) | exhaustive | x0.1:=0; x1.1:=0; x2.1:=0 |
| cell33/h4_iso_xor.json (+1 identical copies) | 2 | 100 | 83 | yes | 75 | 22 | no | 69 | 69 (000) | exhaustive | x0.1:=0; x1.1:=0; x2.1:=0 |
| cell33/hls_3_2_all_s22.json | 2 | 30 | 30 | yes | 18 | 8 | no | 18 | 18 (111) | exhaustive | x0.1:=1; x1.1:=1; x2.1:=1 |
| cell33/isolated_example_and.json | 2 | 53 | 53 | yes | 45 | 13 | no | 42 | 42 (000) | exhaustive | x0.1:=0; x1.1:=0; x2.1:=0 |
| cell33/isolated_example_xor.json | 2 | 57 | 57 | yes | 45 | 13 | no | 46 | 46 (000) | exhaustive | x0.1:=0; x1.1:=0; x2.1:=0 |
| cell33/machine_sort_3_2.json | 2 | 27 | 27 | yes | 18 | 9 | no | 15 | 15 (000) | exhaustive | x0.1:=0; x1.1:=0; x2.1:=0 |
| doubling/plain_3_2.json (+1 identical copies) | 2 | 39 | 33 | yes | 21 | 8 | no | 21 | 21 (000) | exhaustive | x0.1:=0; x1.1:=0; x2.1:=0 |
| isomask/iso_2.json | 2 | 112 | 93 | yes | 65 | 20 | no | 81 | 81 (000) | exhaustive | x0.1:=0; x1.1:=0; x2.1:=0 |
| isomask/iso_3.json | 2 | 112 | 94 | yes | 68 | 20 | no | 82 | 82 (000) | exhaustive | x0.1:=0; x1.1:=0; x2.1:=0 |
| isomask/iso_4.json | 2 | 88 | 71 | yes | 59 | 20 | no | 59 | 59 (000) | exhaustive | x0.1:=0; x1.1:=0; x2.1:=0 |
| isomask/iso_5.json | 2 | 108 | 88 | yes | 66 | 20 | no | 76 | 76 (000) | exhaustive | x0.1:=0; x1.1:=0; x2.1:=0 |
| isomask/iso_6.json | 2 | 98 | 81 | yes | 65 | 20 | no | 69 | 69 (000) | exhaustive | x0.1:=0; x1.1:=0; x2.1:=0 |
| isomask/iso_7.json | 2 | 115 | 94 | yes | 64 | 21 | no | 82 | 82 (000) | exhaustive | x0.1:=0; x1.1:=0; x2.1:=0 |
| keyfix/adv_3_2_0.json | 2 | 333 | 327 | yes | 284 | 2 | no | >=282 | 281 (111) | beam | x1.1:=1; x2.1:=g43; x0.1:=~x1.0 |
| keyfix/adv_3_2_1.json | 2 | 322 | 318 | yes | 273 | 4 | no | >=279 | 279 (000) | beam | x0.1:=0; x1.1:=0; x2.1:=0 |
| keyfix/adv_3_2_3.json | 2 | 342 | 337 | yes | 283 | 4 | no | >=295 | 295 (111) | beam | x0.1:=1; x1.1:=1; x2.1:=1 |
| keyfix/adv_phi_out/3_2_mach_s1.json | 2 | 27 | 27 | no (0 outs) | 18 | 9 | no | 15 | 15 (000) | exhaustive | x0.1:=0; x1.1:=0; x2.1:=0 |
| keyfix/adv_phi_out/3_2_mach_s2.json | 2 | 109 | 69 | no (0 outs) | 55 | 21 | no | 50 | 50 (111) | exhaustive | x0.1:=1; x1.1:=1; x2.1:=1 |
| keyfix/adv_phi_out/3_2_plain_s1.json | 2 | 62 | 43 | no (0 outs) | 30 | 10 | no | 30 | 30 (000) | exhaustive | x0.1:=0; x1.1:=0; x2.1:=0 |
| keyfix/adv_phi_out/3_2_plain_s2.json | 2 | 97 | 77 | no (0 outs) | 62 | 22 | no | 51 | 51 (111) | exhaustive | x0.1:=1; x1.1:=1; x2.1:=1 |
| keyfix/adv_phi_out/3_2_saB_s1.json (+1 identical copies) | 2 | 176 | 107 | no (0 outs) | 91 | 35 | no | >=85 | 85 (000) | beam | x0.1:=0; x1.1:=0; x2.1:=0 |
| keyfix/adv_phi_out/3_2_saB_s2.json (+1 identical copies) | 2 | 190 | 123 | no (0 outs) | 96 | 31 | no | >=104 | 103 (000) | beam | x0.1:=~g13; x1.1:=1; x2.1:=0 |
| keyfix/adv_sem_3_2_best.json (+4 identical copies) | 2 | 27 | 27 | no (0 outs) | 17 | 6 | no | 21 | 21 (000) | exhaustive | x0.1:=0; x1.1:=0; x2.1:=0 |
| keyfix/gen_3_2_1000_0.json | 2 | 906 | 904 | yes | 782 | 17 | no | >=795 | 785 (100) | beam | x0.1:=0; x1.1:=~g3; x2.1:=~g2 |
| keyfix/gen_3_2_1000_1.json | 2 | 867 | 863 | yes | 745 | 35 | no | >=758 | 744 (111) | beam | x0.1:=g3; x1.1:=x2.0; x2.1:=g2 |
| keyfix/gen_3_2_1000_2.json | 2 | 1080 | 1078 | yes | 956 | 12 | no | >=959 | 957 (001) | beam | x0.1:=~x2.1; x1.1:=~x0.0; x2.1:=~g1 |
| keyfix/nat_3_2.json | 2 | 39 | 33 | yes | 21 | 8 | no | 21 | 21 (000) | exhaustive | x0.1:=0; x1.1:=0; x2.1:=0 |
| keyfix/phik2_best/best_3_2.json (+2 identical copies) | 2 | 27 | 27 | no (0 outs) | 17 | 6 | no | 20 | 20 (000) | exhaustive | x0.1:=0; x1.1:=0; x2.1:=0 |
| keyfix/phik2_out/af32_1.json | 2 | 33 | 33 | no (0 outs) | 21 | 9 | no | 23 | 23 (000) | exhaustive | x0.1:=0; x1.1:=0; x2.1:=0 |
| keyfix/phik2_out/af32_2.json | 2 | 39 | 39 | no (0 outs) | 27 | 9 | no | 29 | 28 (000) | exhaustive | x0.1:=x1.1; x1.1:=x2.1; x2.1:=g23 |
| keyfix/phik2_out/c32_11.json | 2 | 26 | 26 | no (0 outs) | 17 | 4 | no | 18 | 18 (000) | exhaustive | x0.1:=0; x1.1:=0; x2.1:=0 |
| keyfix/two_3_2_42.json | 2 | 443 | 437 | yes | 379 | 2 | no | >=376 | 371 (000) | beam | x0.1:=x0.0; x1.1:=0; x2.1:=~g10 |
| keystep/adv_compose_3_2.json (+1 identical copies) | 2 | 27 | 27 | yes | 17 | 6 | no | 21 | 21 (000) | exhaustive | x0.1:=0; x1.1:=0; x2.1:=0 |
| layermenu/adv_chain_3_2_c-1.json | 2 | 372 | 369 | yes | 275 | 20 | no | >=309 | 295 (111) | beam | x0.1:=~g3; x1.1:=0; x2.1:=~g2 |
| layermenu/adv_top_3_2_c-1.json | 2 | 567 | 564 | yes | 482 | 70 | no | >=491 | 483 (000) | beam | x0.1:=0; x1.1:=0; x2.1:=x2.0 |
| layermenu/bestZ_3_2.json (+1 identical copies) | 2 | 39 | 33 | yes | 21 | 8 | no | 21 | 21 (000) | exhaustive | x0.1:=0; x1.1:=0; x2.1:=0 |
| layermenu/ls_3_2_s0.json | 2 | 30 | 30 | yes | 18 | 7 | no | 18 | 18 (111) | exhaustive | x0.1:=1; x1.1:=1; x2.1:=1 |
| layermenu/ls_3_2_s1.json | 2 | 31 | 31 | yes | 18 | 6 | no | 19 | 19 (000) | exhaustive | x0.1:=0; x1.1:=0; x2.1:=0 |
| layermenu/ls_3_2_s2.json | 2 | 38 | 38 | yes | 17 | 5 | no | 24 | 22 (110) | exhaustive | x0.1:=x0.0; x1.1:=~x0.0; x2.1:=0 |
| cell33/circuits/hls_3_3_top_s10.json | 3 | 55 | 55 | yes | 18 | 6 | no | 21 | 21 (000) | exhaustive | x0.2:=0; x1.2:=0; x2.2:=0 |
| cell33/circuits/hunt_top_3_3_top_cap12_s14.json (+3 identical copies) | 3 | 1226 | 1225 | yes | 43 | 4 | no | >=390 | 366 (010) | beam | x0.2:=g4; x1.2:=1; x2.2:=g4 |
| cell33/circuits/hunt_top_3_3_top_cap4_s2.json (+3 identical copies) | 3 | 1265 | 1263 | yes | 28 | 2 | no | >=426 | 426 (001) | beam | x0.2:=0; x1.2:=0; x2.2:=1 |
| cell33/h3_lift_3_3_1_i0.json (+1 identical copies) | 3 | 1317 | 1293 | yes | 661 | 13 | no | >=807 | 807 (000) | beam | x0.2:=0; x1.2:=0; x2.2:=0 |
| cell33/hls_3_3_all_s25.json | 3 | 64 | 64 | yes | 19 | 6 | no | 21 | 19 (000) | exhaustive | x0.2:=~x0.1; x1.2:=x0.1; x2.2:=g14 |
| cell33/hls_3_3_all_s26.json | 3 | 61 | 61 | yes | 20 | 7 | no | 21 | 21 (000) | exhaustive | x0.2:=0; x1.2:=0; x2.2:=0 |
| cell33/hls_3_3_all_s27.json | 3 | 89 | 89 | yes | 18 | 6 | no | 27 | 20 (000) | exhaustive | x0.2:=1; x1.2:=~x0.1; x2.2:=~g18 |
| cell33/m3/ext_3_3_0.json | 3 | 772 | 762 | yes | 13 | 2 | no | >=488 | 488 (000) | beam | x0.2:=0; x1.2:=0; x2.2:=0 |
| cell33/m3/ext_3_3_1.json | 3 | 772 | 762 | yes | 13 | 2 | no | >=487 | 487 (000) | beam | x0.2:=0; x1.2:=0; x2.2:=0 |
| cell33/m3/ext_3_3_10.json | 3 | 772 | 762 | yes | 13 | 2 | no | >=488 | 488 (000) | beam | x0.2:=0; x1.2:=0; x2.2:=0 |
| cell33/m3/ext_3_3_11.json | 3 | 772 | 762 | yes | 12 | 2 | no | >=488 | 488 (000) | beam | x0.2:=0; x1.2:=0; x2.2:=0 |
| cell33/m3/ext_3_3_12.json | 3 | 772 | 762 | yes | 13 | 2 | no | >=487 | 487 (000) | beam | x0.2:=0; x1.2:=0; x2.2:=0 |
| cell33/m3/ext_3_3_13.json | 3 | 772 | 762 | yes | 13 | 2 | no | >=487 | 487 (000) | beam | x0.2:=0; x1.2:=0; x2.2:=0 |
| cell33/m3/ext_3_3_14.json | 3 | 772 | 762 | yes | 13 | 2 | no | >=487 | 487 (000) | beam | x0.2:=0; x1.2:=0; x2.2:=0 |
| cell33/m3/ext_3_3_15.json | 3 | 772 | 762 | yes | 13 | 2 | no | >=488 | 488 (000) | beam | x0.2:=0; x1.2:=0; x2.2:=0 |
| cell33/m3/ext_3_3_16.json | 3 | 772 | 762 | yes | 13 | 2 | no | >=487 | 487 (000) | beam | x0.2:=0; x1.2:=0; x2.2:=0 |
| cell33/m3/ext_3_3_17.json | 3 | 772 | 762 | yes | 13 | 2 | no | >=487 | 487 (000) | beam | x0.2:=0; x1.2:=0; x2.2:=0 |
| cell33/m3/ext_3_3_18.json | 3 | 772 | 762 | yes | 13 | 2 | no | >=487 | 487 (000) | beam | x0.2:=0; x1.2:=0; x2.2:=0 |
| cell33/m3/ext_3_3_19.json | 3 | 772 | 762 | yes | 13 | 2 | no | >=487 | 487 (000) | beam | x0.2:=0; x1.2:=0; x2.2:=0 |
| cell33/m3/ext_3_3_2.json | 3 | 772 | 762 | yes | 13 | 2 | no | >=488 | 488 (000) | beam | x0.2:=0; x1.2:=0; x2.2:=0 |
| cell33/m3/ext_3_3_20.json | 3 | 772 | 762 | yes | 13 | 2 | no | >=487 | 487 (000) | beam | x0.2:=0; x1.2:=0; x2.2:=0 |
| cell33/m3/ext_3_3_21.json | 3 | 772 | 762 | yes | 13 | 2 | no | >=487 | 487 (000) | beam | x0.2:=0; x1.2:=0; x2.2:=0 |
| cell33/m3/ext_3_3_22.json | 3 | 772 | 762 | yes | 13 | 2 | no | >=487 | 487 (000) | beam | x0.2:=0; x1.2:=0; x2.2:=0 |
| cell33/m3/ext_3_3_23.json | 3 | 772 | 762 | yes | 13 | 2 | no | >=487 | 487 (000) | beam | x0.2:=0; x1.2:=0; x2.2:=0 |
| cell33/m3/ext_3_3_24.json | 3 | 772 | 762 | yes | 13 | 2 | no | >=487 | 487 (000) | beam | x0.2:=0; x1.2:=0; x2.2:=0 |
| cell33/m3/ext_3_3_25.json | 3 | 772 | 762 | yes | 13 | 2 | no | >=488 | 488 (000) | beam | x0.2:=0; x1.2:=0; x2.2:=0 |
| cell33/m3/ext_3_3_26.json | 3 | 772 | 762 | yes | 13 | 2 | no | >=487 | 487 (000) | beam | x0.2:=0; x1.2:=0; x2.2:=0 |
| cell33/m3/ext_3_3_27.json | 3 | 772 | 762 | yes | 13 | 2 | no | >=488 | 488 (000) | beam | x0.2:=0; x1.2:=0; x2.2:=0 |
| cell33/m3/ext_3_3_28.json | 3 | 772 | 762 | yes | 13 | 2 | no | >=487 | 487 (000) | beam | x0.2:=0; x1.2:=0; x2.2:=0 |
| cell33/m3/ext_3_3_29.json | 3 | 772 | 762 | yes | 13 | 2 | no | >=487 | 487 (000) | beam | x0.2:=0; x1.2:=0; x2.2:=0 |
| cell33/m3/ext_3_3_3.json | 3 | 772 | 762 | yes | 13 | 2 | no | >=487 | 487 (000) | beam | x0.2:=0; x1.2:=0; x2.2:=0 |
| cell33/m3/ext_3_3_30.json | 3 | 772 | 762 | yes | 13 | 2 | no | >=488 | 488 (000) | beam | x0.2:=0; x1.2:=0; x2.2:=0 |
| cell33/m3/ext_3_3_31.json | 3 | 772 | 762 | yes | 13 | 2 | no | >=487 | 487 (000) | beam | x0.2:=0; x1.2:=0; x2.2:=0 |
| cell33/m3/ext_3_3_32.json | 3 | 772 | 762 | yes | 13 | 2 | no | >=488 | 488 (000) | beam | x0.2:=0; x1.2:=0; x2.2:=0 |
| cell33/m3/ext_3_3_33.json | 3 | 772 | 762 | yes | 13 | 2 | no | >=487 | 487 (000) | beam | x0.2:=0; x1.2:=0; x2.2:=0 |
| cell33/m3/ext_3_3_34.json | 3 | 772 | 762 | yes | 13 | 2 | no | >=487 | 487 (000) | beam | x0.2:=0; x1.2:=0; x2.2:=0 |
| cell33/m3/ext_3_3_35.json | 3 | 772 | 762 | yes | 13 | 2 | no | >=487 | 487 (000) | beam | x0.2:=0; x1.2:=0; x2.2:=0 |
| cell33/m3/ext_3_3_36.json | 3 | 772 | 762 | yes | 13 | 2 | no | >=487 | 487 (000) | beam | x0.2:=0; x1.2:=0; x2.2:=0 |
| cell33/m3/ext_3_3_37.json | 3 | 772 | 762 | yes | 13 | 2 | no | >=487 | 487 (000) | beam | x0.2:=0; x1.2:=0; x2.2:=0 |
| cell33/m3/ext_3_3_38.json | 3 | 772 | 762 | yes | 13 | 2 | no | >=487 | 487 (000) | beam | x0.2:=0; x1.2:=0; x2.2:=0 |
| cell33/m3/ext_3_3_39.json | 3 | 772 | 762 | yes | 13 | 2 | no | >=487 | 487 (000) | beam | x0.2:=0; x1.2:=0; x2.2:=0 |
| cell33/m3/ext_3_3_4.json | 3 | 772 | 762 | yes | 13 | 2 | no | >=487 | 487 (000) | beam | x0.2:=0; x1.2:=0; x2.2:=0 |
| cell33/m3/ext_3_3_5.json | 3 | 772 | 762 | yes | 13 | 2 | no | >=487 | 487 (000) | beam | x0.2:=0; x1.2:=0; x2.2:=0 |
| cell33/m3/ext_3_3_6.json | 3 | 772 | 762 | yes | 13 | 2 | no | >=487 | 487 (000) | beam | x0.2:=0; x1.2:=0; x2.2:=0 |
| cell33/m3/ext_3_3_7.json | 3 | 772 | 762 | yes | 13 | 2 | no | >=487 | 487 (000) | beam | x0.2:=0; x1.2:=0; x2.2:=0 |
| cell33/m3/ext_3_3_8.json | 3 | 772 | 762 | yes | 13 | 2 | no | >=487 | 487 (000) | beam | x0.2:=0; x1.2:=0; x2.2:=0 |
| cell33/m3/ext_3_3_9.json | 3 | 772 | 762 | yes | 13 | 2 | no | >=487 | 487 (000) | beam | x0.2:=0; x1.2:=0; x2.2:=0 |
| cell33/m3/multi_3_3_7_0.json | 3 | 778 | 765 | yes | 13 | 2 | no | >=487 | 487 (000) | beam | x0.2:=0; x1.2:=0; x2.2:=0 |
| cell33/m3/multi_3_3_7_1.json | 3 | 776 | 764 | yes | 13 | 2 | no | >=489 | 489 (000) | beam | x0.2:=0; x1.2:=0; x2.2:=0 |
| cell33/m3/multi_3_3_7_10.json | 3 | 778 | 765 | yes | 13 | 2 | no | >=489 | 489 (000) | beam | x0.2:=0; x1.2:=0; x2.2:=0 |
| cell33/m3/multi_3_3_7_11.json | 3 | 782 | 766 | yes | 13 | 2 | no | >=490 | 490 (000) | beam | x0.2:=0; x1.2:=0; x2.2:=0 |
| cell33/m3/multi_3_3_7_2.json | 3 | 778 | 765 | yes | 13 | 2 | no | >=489 | 489 (000) | beam | x0.2:=0; x1.2:=0; x2.2:=0 |
| cell33/m3/multi_3_3_7_3.json | 3 | 782 | 767 | yes | 13 | 2 | no | >=490 | 490 (000) | beam | x0.2:=0; x1.2:=0; x2.2:=0 |
| cell33/m3/multi_3_3_7_4.json | 3 | 776 | 764 | yes | 13 | 2 | no | >=488 | 488 (000) | beam | x0.2:=0; x1.2:=0; x2.2:=0 |
| cell33/m3/multi_3_3_7_5.json | 3 | 782 | 767 | yes | 13 | 2 | no | >=489 | 489 (000) | beam | x0.2:=0; x1.2:=0; x2.2:=0 |
| cell33/m3/multi_3_3_7_6.json | 3 | 782 | 767 | yes | 13 | 2 | no | >=491 | 491 (000) | beam | x0.2:=0; x1.2:=0; x2.2:=0 |
| cell33/m3/multi_3_3_7_7.json | 3 | 778 | 765 | yes | 13 | 2 | no | >=488 | 488 (000) | beam | x0.2:=0; x1.2:=0; x2.2:=0 |
| cell33/m3/multi_3_3_7_8.json | 3 | 782 | 767 | yes | 13 | 2 | no | >=490 | 490 (000) | beam | x0.2:=0; x1.2:=0; x2.2:=0 |
| cell33/m3/multi_3_3_7_9.json | 3 | 782 | 767 | yes | 13 | 2 | no | >=491 | 491 (000) | beam | x0.2:=0; x1.2:=0; x2.2:=0 |
| cell33/machine_sort_3_3.json | 3 | 54 | 54 | yes | 18 | 6 | no | 18 | 18 (000) | exhaustive | x0.2:=0; x1.2:=0; x2.2:=0 |
| cell33/thin_new/hunt_top_3_3_top_cap16_s17.json (+1 identical copies) | 3 | 1443 | 1442 | yes | 76 | 5 | no | >=674 | 674 (111) | beam | x0.2:=1; x1.2:=1; x2.2:=1 |
| cell33/thin_new/hunt_top_3_3_top_cap16_s24.json (+2 identical copies) | 3 | 1468 | 1467 | yes | 41 | 2 | no | >=501 | 396 (000) | beam | x0.2:=1; x1.2:=g3; x2.2:=0 |
| cell33/thin_new/hunt_top_3_3_top_cap16_s3.json (+2 identical copies) | 3 | 1381 | 1376 | yes | 35 | 2 | no | >=594 | 594 (111) | beam | x0.2:=1; x1.2:=1; x2.2:=1 |
| cell33/thin_new/hunt_top_3_3_top_cap16_s31.json (+2 identical copies) | 3 | 1307 | 1305 | yes | 53 | 2 | no | >=480 | 276 (111) | beam | x0.2:=x1.2; x1.2:=g3; x2.2:=g13 |
| cell33/thin_new/hunt_top_3_3_top_cap16_s44.json (+2 identical copies) | 3 | 1279 | 1278 | yes | 34 | 4 | no | >=379 | 375 (000) | beam | x0.2:=x1.2; x1.2:=g0; x2.2:=1 |
| cell33/thin_new/hunt_top_3_3_top_cap16_s45.json (+2 identical copies) | 3 | 1426 | 1423 | yes | 53 | 3 | no | >=592 | 592 (011) | beam | x0.2:=0; x1.2:=1; x2.2:=1 |
| cell33/thin_new/hunt_top_3_3_top_cap16_s61.json (+1 identical copies) | 3 | 1396 | 1394 | yes | 60 | 6 | no | >=418 | 418 (011) | beam | x0.2:=0; x1.2:=1; x2.2:=1 |
| cell33/thin_new/hunt_top_3_3_top_cap16_s72.json (+2 identical copies) | 3 | 1334 | 1333 | yes | 70 | 4 | no | >=398 | 397 (110) | beam | x0.2:=0; x1.2:=~g28; x2.2:=0 |
| cell33/thin_new/hunt_top_3_3_top_cap30_s10.json | 3 | 1435 | 1433 | yes | 94 | 9 | no | >=482 | 482 (000) | beam | x0.2:=0; x1.2:=0; x2.2:=0 |
| cell33/thin_new/hunt_top_3_3_top_cap30_s107.json | 3 | 1232 | 1230 | yes | 38 | 2 | no | >=323 | 323 (000) | beam | x0.2:=x1.2; x1.2:=0; x2.2:=0 |
| cell33/thin_new/hunt_top_3_3_top_cap30_s110.json | 3 | 1240 | 1240 | yes | 22 | 2 | no | >=324 | 283 (111) | beam | x0.2:=~g2; x1.2:=1; x2.2:=1 |
| cell33/thin_new/hunt_top_3_3_top_cap30_s115.json | 3 | 1556 | 1555 | yes | 68 | 4 | no | >=606 | 588 (010) | beam | x0.2:=0; x1.2:=1; x2.2:=x0.0 |
| cell33/thin_new/hunt_top_3_3_top_cap30_s117.json | 3 | 1316 | 1316 | yes | 42 | 6 | no | >=312 | 296 (111) | beam | x0.2:=g0; x2.2:=1; x1.2:=~g12 |
| cell33/thin_new/hunt_top_3_3_top_cap30_s32.json | 3 | 1199 | 1197 | yes | 87 | 7 | no | >=505 | 451 (000) | beam | x0.2:=0; x1.2:=g3; x2.2:=~x1.0 |
| cell33/thin_new/hunt_top_3_3_top_cap30_s51.json | 3 | 1400 | 1400 | yes | 63 | 2 | no | >=355 | 355 (111) | beam | x0.2:=1; x1.2:=1; x2.2:=1 |
| cell33/thin_new/hunt_top_3_3_top_cap30_s56.json | 3 | 1394 | 1394 | yes | 50 | 2 | no | >=347 | 265 (001) | beam | x0.2:=~g9; x1.2:=0; x2.2:=~g240 |
| cell33/thin_new/hunt_top_3_3_top_cap30_s63.json | 3 | 1536 | 1536 | yes | 29 | 2 | no | >=501 | 501 (111) | beam | x0.2:=1; x1.2:=1; x2.2:=1 |
| cell33/thin_new/hunt_top_3_3_top_cap30_s67.json | 3 | 1335 | 1334 | yes | 66 | 4 | no | >=350 | 350 (111) | beam | x0.2:=1; x1.2:=1; x2.2:=1 |
| cell33/thin_new/hunt_top_3_3_top_cap30_s73.json | 3 | 1274 | 1273 | yes | 104 | 4 | no | >=454 | 423 (111) | beam | x0.2:=x1.2; x1.2:=1; x2.2:=x1.1 |
| cell33/thin_new/hunt_top_3_3_top_cap30_s80.json | 3 | 1491 | 1489 | yes | 43 | 2 | no | >=556 | 556 (111) | beam | x0.2:=1; x1.2:=1; x2.2:=1 |
| cell33/thin_new/hunt_top_3_3_top_cap30_s92.json | 3 | 1373 | 1373 | yes | 96 | 9 | no | >=402 | 402 (011) | beam | x0.2:=~x1.2; x1.2:=1; x2.2:=1 |
| cell33/thin_new/hunt_top_3_3_top_cap30_s99.json | 3 | 1282 | 1281 | yes | 83 | 8 | no | >=360 | 360 (000) | beam | x0.2:=0; x1.2:=0; x2.2:=0 |
| cell33/thin_new/hunt_top_3_3_top_cap8_s61.json | 3 | 1410 | 1409 | yes | 46 | 6 | no | >=471 | 471 (000) | beam | x0.2:=0; x1.2:=0; x2.2:=0 |
| doubling/plain_3_3.json (+1 identical copies) | 3 | 63 | 54 | yes | 21 | 8 | no | 21 | 21 (000) | exhaustive | x0.2:=0; x1.2:=0; x2.2:=0 |
| keyfix/adv_3_3_0.json | 3 | 702 | 695 | yes | 339 | 2 | no | >=342 | 342 (000) | beam | x0.2:=0; x1.2:=0; x2.2:=0 |
| keyfix/adv_phi_out/3_3_mach_s1.json | 3 | 270 | 196 | no (0 outs) | 93 | 28 | no | >=92 | 92 (000) | beam | x0.2:=x1.2; x1.2:=0; x2.2:=0 |
| keyfix/adv_phi_out/3_3_mach_s2.json | 3 | 77 | 66 | no (0 outs) | 25 | 8 | no | 24 | 24 (000) | exhaustive | x0.2:=0; x1.2:=0; x2.2:=0 |
| keyfix/adv_phi_out/3_3_sem_s1.json (+1 identical copies) | 3 | 96 | 53 | no (0 outs) | 20 | 7 | no | 21 | 18 (000) | exhaustive | x0.2:=x0.1; x1.2:=x1.1; x2.2:=x2.1 |
| keyfix/adv_sem_3_3_best.json | 3 | 1949 | 53 | no (0 outs) | 20 | 7 | no | >=21 | 18 (000) | beam | x0.2:=x0.1; x1.2:=x1.1; x2.2:=x2.1 |
| keyfix/gen_3_3_1000_0.json | 3 | 1581 | 1580 | yes | 65 | 11 | no | >=310 | 82 (010) | beam | x0.2:=x0.1; x1.2:=~g4; x2.2:=~x0.0 |
| keyfix/isoadv_3_3_dce.json (+1 identical copies) | 3 | 771 | 762 | yes | 12 | 2 | no | >=488 | 488 (000) | beam | x0.2:=0; x1.2:=0; x2.2:=0 |
| keyfix/nat_3_3.json | 3 | 63 | 54 | yes | 21 | 8 | no | 21 | 21 (000) | exhaustive | x0.2:=0; x1.2:=0; x2.2:=0 |
| keyfix/phik2_best/best_3_3.json | 3 | 50 | 50 | no (0 outs) | 18 | 6 | no | 20 | 17 (000) | exhaustive | x0.2:=x0.1; x1.2:=x1.1; x2.2:=x2.1 |
| keyfix/phik2_out/af33_3.json | 3 | 52 | 52 | no (0 outs) | 20 | 7 | no | 18 | 17 (000) | exhaustive | x0.2:=x0.1; x1.2:=x1.1; x2.2:=x2.1 |
| keyfix/phik2_out/c33_21.json | 3 | 46 | 46 | no (0 outs) | 16 | 4 | no | 16 | 15 (000) | exhaustive | x0.2:=x1.2; x1.2:=x2.1; x2.2:=x2.1 |
| keyfix/two_3_3_1.json | 3 | 721 | 718 | yes | 306 | 2 | no | >=339 | 339 (000) | beam | x0.2:=0; x1.2:=0; x2.2:=0 |
| layermenu/bestZ_3_3.json (+1 identical copies) | 3 | 57 | 57 | yes | 21 | 8 | no | 21 | 21 (000) | exhaustive | x0.2:=0; x1.2:=0; x2.2:=0 |
| layermenu/ls_3_3_s1.json | 3 | 81 | 81 | yes | 18 | 6 | no | 27 | 21 (000) | exhaustive | x0.2:=1; x1.2:=~x0.1; x2.2:=~g18 |
| layermenu/ls_3_3_s2.json | 3 | 55 | 55 | yes | 18 | 6 | no | 21 | 21 (000) | exhaustive | x0.2:=0; x1.2:=0; x2.2:=0 |
