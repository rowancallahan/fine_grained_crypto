# Key-fixing death-set census (keystep)

Scripts: `census.py` (death sets, classification, `kills_only`), `run_census.py` -> `census.json`/`census_all.txt` (all SL sorter
families at (2,2),(2,3),(3,2),(3,3),(4,2) in the repo + new adversaries), `gen_md.py` -> `census_table.md` (full per-family table, below),
`enum_set.py` (SAT enumeration, one circuit per gate-function-set; blocks every circuit containing a found set), `enum_one.py`, `analyze_circs.py`, `nets41.py`,
`compose.py`, `sa.py` (adversaries), `small_cases.txt`.  Convention: classes = non-trivial gate classes up to complement in gate order; class dies under
rho if image is trivial (const / +-free var) or equals the image of an earlier class.  kill = |D| (agrees with verify_sl.py losses; spot-checked).
Shared-class tags: reader = class has a gate directly reading a key-k variable; out = class is a sorter output; other = neither (onlykey: none ever).
Tags can overlap (sums over keys in the table).

## (1) Verdict
* The two death sets are NOT disjoint. n=2: D0 = D1 up to a few classes (|inter| = min(|D0|,|D1|), ratio 1.00; e.g. opt(2,2): 7/7/7/7).
  n>=3: inter/min(|D0|,|D1|) is ~0.40-0.67 for the bottom keys and ~0.9-1.0 for the top key (the key whose outputs are the max/min bits die under both). Plain/best families: ratio exactly 0.45-0.5 for non-top keys.
  Shared classes are mostly 'reader' classes (touching key-k variables: they die under either constant, Lemma T), plus (top key only) all output classes, plus 'other' = comparator descendants of dead wires. Never a class depending only on key k.
* Each |D_{k,c}| >= 2w-1 holds in EVERY family (min over all families/keys/c: (2,2):7, (2,3):12, (3,2):4, (3,3):6, (4,2):4). The minima 2w are attained only by masked/adversarial single-key families (adv_*) at the designated key, and there the other keys kill 100s.
  For sorter-containing minimal-ish families (N <= 100): min |D| = 7 (2,2), 12 (2,3), 14-16 (3,2), 17+ (3,3), 15+ (4,2) -- far above 2w-1.
* |D0 u D1| >= 4w-2 holds everywhere (min over family,key: (2,2) 7 [opt 4w-2=6], (2,3) 13 [10], (3,2) 15 (adv_compose; plain 22) [6], (3,3) 34 [10], (4,2) 15 (masked adv_4_2_0) / 21 (compose) [6]).
  It holds NOT because of disjointness but because each death set is already much larger than 2w.
* min over families of max_{k,c} kill: (2,2) 7 (opt, exhaustive), (2,3) 17 (sa_2_3, N=17), (3,2) 15 (adv_compose/sa), (3,3) 36 (hls_3_3_top_s10 / machine), (4,2) 15 (adv_compose_4_2); vs 4w-3: 5, 9, 5, 9, 5.
  Previously known bests: 18 for (2,3),(3,2),(4,2).

## (2) Exact small cases (w=1 : 2w-1=1, 4w-2=2, 4w-3=1)
SAT = cadical153 via satenum (Knuth normal form + symmetry clauses extra=2), blocking = by gate-function SET (so a found set also blocks its supersets: for size > opt this lists
the set-minimal ones only; min-of-max-kill is unaffected because kill is monotone under adding classes).
| case | enumeration | distinct class-sets | min over sets of max kill | min union | min|D| |
|---|---|---|---|---|---|
| (3,1) s=6 (opt) | EXHAUSTED (12 circuits) | 6 | 4 | 4 | 4 |
| (3,1) s=7 | EXHAUSTED | 114 | 4 (66 sets at 4, 48 at 5) | 3 | 2 |
| (3,1) s=8 | CAPPED at 300 s total (UNKNOWN beyond) | 2480 found | 4 (62 at 4, 1703 at 5, 715 at 6) | 3 | 3 |
| (4,1) s=10 (opt) | SAT: 1 solution found, enumeration unfinished (solver call >120 s, UNKNOWN). Complete for comparator networks: 12 networks, 3 sets | 3 (networks) | 4 | 6 | 4 |
| (4,1) s=12 | only comparator networks (900 networks, 408 sets); SAT not run | 408 | 4 (3 sets, those are 10-class) , 6 for the 12-class ones | 6 | 4 |
| (2,2) s=9 (opt) | EXHAUSTED: 54 class-sets (stored 165 circuits cover only 9 of them: sample) | 54 | 7 (6 sets), 8 (42), 9 (6) | 7 | 7 |
| (2,2) s=10 | CAPPED (309 s) | 47 found | 8 | 8 | 7 |
| (2,2) s=11 | not run beyond early 100 s sample in enum_one (478 circuits, unfinished) | - | - | - | - |
(2,2): the exact-optimum 7 (exact22.py) is attained by 6 of the 54 optimal class-sets: min-max-kill over optimal circuits = 7 = exact family optimum.
For (3,1),(4,1): min max kill = 4 = 4w; no set has max kill <= 4w-3 = 1 (nor <= 4w-2 = 2).
Census on them: inter range (3,1) s6: 2-4 of |D| 4-5 (not disjoint); (2,2): inter 6-8 of |D| 7-9 (nearly identical sets).

## (3) Adversary against the two-sided lemma (all 2n extreme fixings kill <= 4w-3)
Reduction: kill is monotone under adding classes, so min over SL families = min over sorter circuits of the max kill (extras cannot help).
* (2,2): exhaustive (exact22.py, ALLFIX.md) + enumeration above: optimum 7 > 5. No hit.
* A. `compose.py`: comparator networks whose comparators are the (2,2) optimal/near-optimal circuits found above (hill climb over choices/networks): (3,2) best max kill 15 (adv_compose_3_2.json, N=27, kills 14,15,14,13,14,14), (4,2) best 15 (adv_compose_4_2.json, N=46).
* B. `sa.py` local search (gate rewire/op change preserving all outputs): (2,3) 17 (sa_2_3_c.json, N=17, exact up to complement), (3,2) 15, (4,2) 15 (no improvement beyond A).
* verify_sl.py confirms exactness/SL-validity and the losses. Thresholds 4w-3 = 5 / 9 / 5: NOT reached; best achieved min-of-max kill = 15 (3,2), 15 (4,2), 17 (2,3).  No hit found (not a proof for n>=3).

## Full census table (every family; N, kill extremes, death-set sizes, per-key ranges)

### (n,w)=(2,2)   2w-1=3, 4w-2=6, 4w-3=5

| family | N | maxkill | minkill | min/max \|D\| | \|D0∩D1\| range over keys | \|D0∪D1\| range | shared: reader/out/other (sum over keys) |
|---|---|---|---|---|---|---|---|
| keyfix/opt_2_2.json | 9 | 7 | 7 | 7/7 | 7-7 | 7-7 | 9/8/1 |
| keyfix/plain_2_2.json | 11 | 11 | 9 | 9/11 | 9-9 | 11-11 | 12/8/2 |
| machine/circuits/sort_2_2.json | 9 | 9 | 8 | 8/9 | 8-8 | 9-9 | 9/8/2 |

min over families of maxkill: 7  (['opt_2_2.json']); min over families,keys of |D0∪D1|: 7; min |D_(k,c)| anywhere: 7; max |D0∩D1|/min(|D0|,|D1|): 1.00; min of same ratio: 1.00

### (n,w)=(3,2)   2w-1=3, 4w-2=6, 4w-3=5

| family | N | maxkill | minkill | min/max \|D\| | \|D0∩D1\| range over keys | \|D0∪D1\| range | shared: reader/out/other (sum over keys) |
|---|---|---|---|---|---|---|---|
| c33/circuits/hls_3_2_top_s3.json | 30 | 18 | 15 | 15/18 | 9-15 | 19-24 | 17/5/15 |
| c33/hls_3_2_all_s22.json | 30 | 19 | 16 | 16/19 | 10-16 | 20-24 | 18/5/17 |
| c33/machine_sort_3_2.json | 27 | 18 | 16 | 16/18 | 8-14 | 18-26 | 13/6/12 |
| doubling/plain_3_2.json | 33 | 22 | 18 | 18/22 | 9-17 | 22-31 | 18/6/13 |
| keyfix/adv_3_2_0.json | 327 | 256 | 4 | 4/256 | 3-194 | 42-289 | 147/8/235 |
| keyfix/adv_3_2_1.json | 318 | 256 | 8 | 8/256 | 8-197 | 35-281 | 154/14/222 |
| keyfix/adv_3_2_3.json | 337 | 260 | 6 | 6/260 | 5-201 | 48-296 | 156/12/231 |
| keyfix/gen_3_2_1000_0.json | 904 | 226 | 142 | 142/226 | 63-110 | 241-288 | 8/4/252 |
| keyfix/gen_3_2_1000_1.json | 863 | 218 | 148 | 148/218 | 70-115 | 259-302 | 6/5/263 |
| keyfix/gen_3_2_1000_2.json | 1078 | 239 | 141 | 141/239 | 67-119 | 246-320 | 6/1/265 |
| keyfix/plain_3_2.json | 33 | 22 | 18 | 18/22 | 9-17 | 22-31 | 18/6/13 |
| keystep/adv_compose_3_2.json | 27 | 15 | 13 | 13/15 | 7-12 | 15-22 | 14/6/7 |
| keystep/sa_3_2_b.json | 27 | 15 | 13 | 13/15 | 7-12 | 15-22 | 14/6/7 |
| layermenu/adv_chain_3_2_c-1.json | 369 | 198 | 122 | 122/198 | 78-92 | 192-259 | 11/9/232 |
| layermenu/adv_top_3_2_c-1.json | 564 | 350 | 185 | 185/350 | 146-250 | 263-413 | 255/13/355 |
| layermenu/bestZ_3_2.json | 33 | 22 | 17 | 17/22 | 9-17 | 22-31 | 18/6/11 |
| layermenu/best_3_2.json | 33 | 22 | 17 | 17/22 | 9-17 | 22-31 | 18/6/11 |
| layermenu/ls_3_2_s0.json | 30 | 19 | 16 | 16/19 | 10-15 | 20-24 | 18/6/15 |
| layermenu/ls_3_2_s1.json | 31 | 20 | 14 | 14/20 | 8-12 | 22-28 | 17/6/10 |
| layermenu/ls_3_2_s2.json | 38 | 26 | 16 | 16/26 | 10-14 | 28-34 | 16/4/17 |
| machine/circuits/sort_3_2.json | 27 | 18 | 16 | 16/18 | 8-14 | 18-26 | 13/6/12 |
| twokey/adv_3_2_0.json | 327 | 256 | 4 | 4/256 | 3-194 | 42-289 | 147/8/235 |
| twokey/adv_3_2_1.json | 318 | 256 | 8 | 8/256 | 8-197 | 35-281 | 154/14/222 |
| twokey/adv_3_2_3.json | 337 | 260 | 6 | 6/260 | 5-201 | 48-296 | 156/12/231 |

min over families of maxkill: 15  (['adv_compose_3_2.json', 'sa_3_2_b.json']); min over families,keys of |D0∪D1|: 15; min |D_(k,c)| anywhere: 4; max |D0∩D1|/min(|D0|,|D1|): 1.00; min of same ratio: 0.44

### (n,w)=(4,2)   2w-1=3, 4w-2=6, 4w-3=5

| family | N | maxkill | minkill | min/max \|D\| | \|D0∩D1\| range over keys | \|D0∪D1\| range | shared: reader/out/other (sum over keys) |
|---|---|---|---|---|---|---|---|
| doubling/plain_4_2.json | 55 | 22 | 18 | 18/22 | 9-9 | 31-31 | 24/0/12 |
| keyfix/adv_4_2_0.json | 759 | 362 | 4 | 4/362 | 2-251 | 15-445 | 348/10/314 |
| keyfix/gen_4_2_1000_0.json | 1762 | 102 | 28 | 28/102 | 7-81 | 53-122 | 37/5/99 |
| keyfix/plain_4_2.json | 55 | 22 | 18 | 18/22 | 9-9 | 31-31 | 24/0/12 |
| keystep/adv_compose_4_2.json | 46 | 15 | 14 | 14/15 | 7-7 | 21-22 | 16/0/12 |
| keystep/sa_4_2_b.json | 46 | 15 | 14 | 14/15 | 7-7 | 21-22 | 16/0/12 |
| layermenu/bestZ_4_2.json | 55 | 22 | 18 | 18/22 | 9-9 | 31-31 | 24/0/12 |
| layermenu/best_4_2.json | 55 | 22 | 18 | 18/22 | 9-9 | 31-31 | 24/0/12 |
| layermenu/ls_4_2_s1.json | 61 | 26 | 19 | 19/26 | 10-13 | 34-35 | 25/0/19 |
| layermenu/ls_4_2_s2.json | 55 | 23 | 17 | 17/23 | 9-10 | 31-31 | 28/0/9 |
| machine/circuits/sort_4_2.json | 45 | 18 | 16 | 16/18 | 8-8 | 26-26 | 18/0/14 |
| twokey/adv_4_2_0.json | 759 | 362 | 4 | 4/362 | 2-251 | 15-445 | 348/10/314 |

min over families of maxkill: 15  (['adv_compose_4_2.json', 'sa_4_2_b.json']); min over families,keys of |D0∪D1|: 15; min |D_(k,c)| anywhere: 4; max |D0∩D1|/min(|D0|,|D1|): 0.80; min of same ratio: 0.19

### (n,w)=(2,3)   2w-1=5, 4w-2=10, 4w-3=9

| family | N | maxkill | minkill | min/max \|D\| | \|D0∩D1\| range over keys | \|D0∪D1\| range | shared: reader/out/other (sum over keys) |
|---|---|---|---|---|---|---|---|
| doubling/plain_2_3.json | 18 | 18 | 14 | 14/18 | 14-14 | 18-18 | 18/12/4 |
| keyfix/gen_2_3_1000_0.json | 291 | 238 | 213 | 213/238 | 189-200 | 262-264 | 8/12/366 |
| keyfix/gen_2_3_1000_1.json | 276 | 258 | 220 | 220/258 | 192-224 | 251-264 | 12/12/390 |
| keyfix/plain_2_3.json | 18 | 18 | 14 | 14/18 | 14-14 | 18-18 | 18/12/4 |
| keystep/sa_2_3_b.json | 17 | 17 | 13 | 13/17 | 13-17 | 13-17 | 18/12/8 |
| keystep/sa_2_3_c.json | 17 | 17 | 13 | 13/17 | 13-17 | 13-17 | 18/12/8 |
| machine/circuits/sort_2_3.json | 18 | 18 | 12 | 12/18 | 12-16 | 18-18 | 20/12/4 |

min over families of maxkill: 17  (['sa_2_3_b.json', 'sa_2_3_c.json']); min over families,keys of |D0∪D1|: 13; min |D_(k,c)| anywhere: 12; max |D0∩D1|/min(|D0|,|D1|): 1.00; min of same ratio: 0.87

### (n,w)=(3,3)   2w-1=5, 4w-2=10, 4w-3=9

| family | N | maxkill | minkill | min/max \|D\| | \|D0∩D1\| range over keys | \|D0∪D1\| range | shared: reader/out/other (sum over keys) |
|---|---|---|---|---|---|---|---|
| c33/circuits/hls_3_3_top_s10.json | 55 | 36 | 23 | 23/36 | 12-23 | 36-49 | 27/9/15 |
| c33/circuits/hunt_top_3_3_top_cap12_s14.json | 1225 | 389 | 54 | 54/389 | 38-220 | 104-525 | 159/3/227 |
| c33/circuits/hunt_top_3_3_top_cap4_s2.json | 1263 | 376 | 133 | 133/376 | 77-191 | 212-480 | 178/4/181 |
| c33/hls_3_3_all_s25.json | 64 | 44 | 25 | 25/44 | 13-24 | 47-56 | 29/7/23 |
| c33/hls_3_3_all_s26.json | 61 | 42 | 24 | 24/42 | 13-24 | 42-55 | 29/9/16 |
| c33/hls_3_3_all_s27.json | 89 | 71 | 25 | 25/71 | 19-24 | 56-83 | 28/9/31 |
| c33/machine_sort_3_3.json | 54 | 36 | 24 | 24/36 | 12-27 | 36-48 | 32/9/15 |
| c33/tn/hunt_top_3_3_top_cap16_s14.json | 1225 | 389 | 54 | 54/389 | 38-220 | 104-525 | 159/3/227 |
| c33/tn/hunt_top_3_3_top_cap30_s110.json | 1240 | 294 | 92 | 92/294 | 47-115 | 195-362 | 199/3/74 |
| c33/tn/hunt_top_3_3_top_cap30_s51.json | 1400 | 384 | 138 | 138/384 | 75-155 | 211-475 | 243/0/131 |
| c33/tn/hunt_top_3_3_top_cap8_s24.json | 1467 | 514 | 113 | 113/514 | 60-175 | 211-651 | 213/6/161 |
| doubling/plain_3_3.json | 54 | 36 | 28 | 28/36 | 14-26 | 34-50 | 27/9/21 |
| keyfix/adv_3_3_0.json | 695 | 504 | 6 | 6/504 | 3-406 | 36-589 | 337/13/354 |
| keyfix/gen_3_3_1000_0.json | 1580 | 184 | 39 | 39/184 | 12-116 | 77-226 | 9/1/139 |
| keyfix/plain_3_3.json | 54 | 36 | 28 | 28/36 | 14-26 | 34-50 | 27/9/21 |
| layermenu/bestZ_3_3.json | 57 | 38 | 25 | 25/38 | 13-25 | 38-53 | 23/9/21 |
| layermenu/best_3_3.json | 57 | 38 | 25 | 25/38 | 13-25 | 38-53 | 23/9/21 |
| layermenu/ls_3_3_s1.json | 81 | 63 | 24 | 24/63 | 17-23 | 53-75 | 28/9/28 |
| layermenu/ls_3_3_s2.json | 55 | 36 | 23 | 23/36 | 13-23 | 36-50 | 27/9/16 |
| machine/circuits/sort_3_3.json | 54 | 36 | 24 | 24/36 | 12-27 | 36-48 | 32/9/15 |
| twokey/adv_3_3_0.json | 695 | 504 | 6 | 6/504 | 3-406 | 36-589 | 337/13/354 |

min over families of maxkill: 36  (['hls_3_3_top_s10.json', 'machine_sort_3_3.json', 'plain_3_3.json']); min over families,keys of |D0∪D1|: 34; min |D_(k,c)| anywhere: 6; max |D0∩D1|/min(|D0|,|D1|): 1.00; min of same ratio: 0.31
