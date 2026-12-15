# Weighted measures mu on NAND circuits (T5) and two-key restrictions (T6)

Scripts and raw output in `weighted_mu/` (Python only; pool = the 86 verified sorters of `cut_stack/pool.py`, dumped to `pool.json`; 772 (circuit, key, bit) instances for T5, 1644 (circuit, key pair, constants) instances for T6). Labels: **[Lean]** proved in `SortVsCheck/Nand/*.lean`, **[arg]** argued here (not in Lean), **[meas]** measured on the pools / SAT, **[def]** definition.

## 0. The measure
**[def]** For a family S of distinct functions (Lean: `NSL` family, `M` = members that are not constants / positive literals; a negated literal counts):
* free: constants, positive literals;
* a negated literal member ~x_p costs alpha (it is NAND(x_p,x_p));
* every other member lies in a complement class {f,~f}; a class costs 1 if one of f,~f is a member, 1+alpha if both are (the earlier one is a genuine NAND(u,v), u!=v, the later one is NAND(f,f)).

mu_alpha(S) = #classes + alpha * (#classes with both members + #negated-literal members).
* alpha=1: mu = M (Lean). alpha=0: mu = class count N (negations free), i.e. "count up to negation once, inverter of an existing member costs 0". alpha in (0,1) is the "fractional polarity charge". So candidates (a) and (b) of the task are one family.
* **(i) mu_alpha <= size [arg, easy]**: dedupe the circuit (never raises mu: deleting a duplicate gate lowers it, rewiring readers can only turn NAND(u,v) into an inverter); in a deduplicated circuit the earlier member of a complementary pair has two distinct inputs, so the syntactic cost (#NAND(u,v), u!=v) + alpha*(#NAND(y,y)) is >= mu_alpha(S) and <= size. Also mu_alpha <= mu_1 = M pointwise, so **no alpha can give a better SIZE lower bound than the true minimum of M** (see verdict).
* alpha>1 violates (i) (mu <= alpha*size); rescaled to (two-input + alpha inv)/alpha it is <= size but the forced drop (1+2alpha)/alpha only decreases, so it is worse.
* **(ii) drop under x:=0.** `Dies` (Lean, PerBit.lean) = non-atom member becomes constant/positive literal. Class accounting **[arg]**: a dying member's class loses >= 1 (const death kills the complement too; a literal death turns the complement into ~p, weight alpha, so 1+alpha -> alpha), except a dying negated literal ~x, which loses alpha.

## 1. Sorter side: forced per-bit drop (T5.2)
Lean's three deaths (`three_deaths`, `nf_perbit_three`, `PerBitM.M_kill_three`, used by `nand_sorter_perbit : 3nw <= size + w + 1`) give a set D of >= 3 dying members, in two cases:
* **A (mo = NAND(u,v), u!=v both non-atoms)**: D = {mo,u,v}. None is a negated literal (u=~x would give mo = x, an atom). mo~u in one class is possible (u<=v), u~v is impossible. So >= 2 classes, drop >= 1+alpha (the pair class) + 1 >= **2+alpha**.
* **B (inverter case: mo = ~t, t a non-atom member)**: D = {mo,t,d}. mo,t are one class with both members in S: drop **1+alpha**. The third death d is a different class: drop >= 1, **or exactly alpha if d = ~x_target** (the inverter NAND(x,x), which is always a legal third death: it is a wire that changes with x).
* Provable (argued) drop per bit: **c_alpha = min(2+alpha, 1+2alpha) = 1+2alpha**. At alpha=1 this is the Lean theorem (3). At alpha=0 only **1** per bit survives.
* The minimum is attained: [meas] 4 instances of 772 (mm_bucket/bk_best, (3,2) key2 bit1 and (3,3) key2 bit2) have exactly 3 dying members: mo->0 with its complement in S, ->1 with complement in S, and ~x->1. Death-only drop equals 1,1.5,2,2.5,3 for alpha=0..1 there. No instance violates 1+2alpha (0 of 772x5).
* Which parts are in Lean: only alpha=1. The class bookkeeping (each dying class drops >= 1, case split A/B above, ~x exception) is argued; it needs about one lemma on top of `three_deaths` (it already returns the explicit sets {mo,u,v} / {mo,t,d}), not formalised.

**Measured on the pools** (`sorter_drop_out.txt`; "death-only" = weight of classes containing a dying member, no merge credit; "total" = mu(S_j)-mu(S_{j+1}) including merges; Lean convention: ~x_p counts, so alpha=1 minima are smaller than the `BITKILL.md` ones, which treat all literals as free):

| alpha | provable c_alpha | pool min death-only per bit | pool min total per bit (over circuit,key,bit) | pool min total per key-bit (sum over the key's w bits / w), (3,2) (3,3) (4,2) (4,3) |
|---|---|---|---|---|
| 0 | 1.00 | 1.00 | 4.00 | 8.00 11.33 8.00 13.67 |
| 0.25 | 1.50 | 1.50 | 4.75 | 9.00 11.33 9.25 13.17 |
| 0.5 | 2.00 | 2.00 | 5.50 | 8.50 11.33 9.00 12.67 |
| 0.75 | 2.50 | 2.50 | 6.25 | 7.75 11.33 8.75 12.17 |
| 1 | 3.00 | 3.00 | 5.00 | 7.00 11.33 8.50 11.67 |

Death-only minima by cell at alpha=1: 3,3,5,5; at alpha=0: 1,1,2,2. Merges are what lifts the total to 4..7 per bit and 7..13 per key-bit; merges are not forced by any proved lemma (cut_stack.md Part 3: ~40% of inverter-consumers merge, 33-44% survive).
mo has its complement among the members/atoms (inverter-type) in 56-74% of all instances ([meas], `mo_inv` in `sorter_drop.json`: 76/102, 105/162, 123/208, 167/300 = 74%, 65%, 59%, 56%) so the inverter branch B is the typical branch, not a corner.

## 2. Checker side (T5.1)
Gate type counts (inverter = NAND(y,y)); all circuits verified exhaustively against the spec by `checker_mu.py` (0 failures). Per added key (n -> infinity), exact differences between n and n+2 (`checker_limit_out.txt`), and n-finite formulas:

* **A chain, the proved one** (`Checker.lean`: L=2 via NAND(a,NAND(b,b)), M=5, AND=2 = NAND+inverter): per pair 5w-3 gates of which **1 inverter** (LSB ~b), tree: n-2 nodes each NAND+inverter. Total (n-1)(5w-3)+2(n-2): two-input (n-1)(5w-4)+(n-2), inverters (n-1)+(n-2). mu_alpha = (n-1)(5w-4+alpha)+(n-2)(1+alpha); per key 5w-3+2alpha.
* **B chain, inverter-free comparators**: LSB as g=NAND(a,b), r=NAND(a,g) (same 2 gates, the inverter is not needed; `SortVsCheck` uses ~b but nothing forces it). Inverters only in the AND tree: per key 5w-2+alpha. A trade: B is worse than A for alpha<1.
* **C tail** (3-key tail, saves 1 per two pairs): per key two-input 5w-3.5, inverters 2: 5w-3.5+2alpha.
* **D inverter-rich chain [meas/constructed, verified n*w<=16]**: step z'=NAND(NAND(z,~a),NAND(b,NAND(a,~z))) = 4 two-input + 2 inverters (SAT cell, `sat_mu.py step`: the minimum size 5 admits 0 inverters at most, size 6 admits up to 2). Per key 4w-2+alpha*2w. Beats A/B/C exactly when alpha < w/(2w-1) (~1/2).
* Pool circuits `circ_check_*_BASE/maj` (inverter-rich B2-derived circuits) have mu_0 = 4w-3 for n=2 (w=2,3,4: 5, 9, 13) with 2w-1 inverters, matching D.
* **[meas, SAT] exact small cells** (`sat_mu.py`, `sat_out/`): minimum two-input count with free inverters (mu*_0, window of sizes s..s+4): (2,1) 1, (3,1) 3, (4,1) 5, (5,1) <= 7: **2n-3**; (2,2) 5 (= 4w-3, matching D; (2,3) not finished within the time cap), i.e. 2 per key at alpha=0 against 3 per key (3n-4) at alpha=1. Inverter-free checkers exist at the minimum size for (2,1) 2, (3,1) 5, (2,2) 7, but **not for (4,1)** (size 8 UNSAT without inverters, size 9 SAT; `sat_out/noinv.txt`). So the true minimum number of inverters is 0 for n<=3 and >= 1 for (4,1); the tree inverters can sometimes be absorbed but not always; for large w the inverter count is O(1) per key against 5w two-input gates, so it changes mu per key-bit by O(alpha/w) only. I could not argue a general min-inverter count; I do not need it (an upper bound on checker mu is what the comparison uses).

Best checker mu_alpha per key-bit, n -> infinity (min over A,B,C,D; letter = winner; `tables_out.txt`):

| alpha | w=1 | w=2 | w=3 | w=4 | w=8 | w -> infinity |
|---|---|---|---|---|---|---|
| 0 | 2.00 (A) | 3.00 (D) | 3.33 (D) | 3.50 (D) | 3.75 (D) | 4 (D) |
| 0.25 | 2.50 (A) | 3.50 (C) | 3.83 (D) | 4.00 (D) | 4.25 (D) | 4.5 (D) |
| 0.5 | 3.00 (A) | 3.75 (C) | 4.17 (C) | 4.38 (C) | 4.69 (C) | 5 |
| 0.75 | 3.50 (A) | 4.00 (C) | 4.33 (C) | 4.50 (C) | 4.75 (C) | 5 |
| 1 | 4.00 (A) | 4.25 (C) | 4.50 (C) | 4.62 (C) | 4.81 (C) | 5 |
(For alpha=1 the Lean-proved checker has (5w-1)/w per key-bit, i.e. 4.0, 4.5, 4.67, 4.75, 4.875, 5.)

## 3. The table (T5.3): sorter forced per key-bit vs checker per key-bit
Per key-bit normalisation: the sorter bound 3nw-w-1 spread over nw bits is 3-(w+1)/(nw) -> 3 per key-bit (exactly: 5w-1 for the first two keys, then 3w per key, i.e. c_alpha*w per added key); the checker (n-1)(5w-3)+2(n-2) over nw bits -> (5w-1)/w per key-bit as n->infinity, (n-1)/n of that at finite n. For the weighted model the same with mu_alpha. "provable separation" needs sorter c_alpha > checker best.

| alpha | sorter forced per key-bit, provable (c_alpha) | sorter measured min (pools, includes merges), per key-bit | checker mu best per key-bit (w=1 / w=2 / w=8 / w->inf) | separation provable? | separation measured? |
|---|---|---|---|---|---|
| 0 (class-based) | 1.00 [arg] | 8.0 - 13.7 | 2.0 / 3.0 / 3.75 / 4 | **no** (1 < 2) | yes (merges not forced) |
| 0.25 | 1.50 [arg] | 9.0 - 13.2 | 2.5 / 3.5 / 4.25 / 4.5 | no | yes |
| 0.5 | 2.00 [arg] | 8.5 - 12.7 | 3.0 / 3.75 / 4.69 / 5 | no | yes |
| 0.75 | 2.50 [arg] | 7.75 - 12.2 | 3.5 / 4.0 / 4.75 / 5 | no | yes |
| 1 (= M) | **3.00 [Lean]** | 7.0 - 11.7 | 4.0 / 4.25 / 4.81 / 5 | **no** (3 < 4) | yes |

(measured columns: pools of (3,2),(3,3),(4,2),(4,3) with w<=3 and n<=4; "sorter measured" is the minimum over circuits and keys of the total mu drop of one key's bits, divided by w; it exceeds 5 but is not a lower bound for any larger family, since it counts merges that no lemma forces.)

Finite exact comparison at alpha=1 using only Lean results: sorter >= 3nw-w-1 vs checker <= (n-1)(5w-3)+2(n-2). n=2: 5w-1 > 5w-3 for all w (strict, already in `TwoKeyNand`). n=3: 8w-1 > 10w-4 only for w=1. n>=4: never (4: 11w-1 vs 15w-5). So the weighting does not change the picture for n,w large.

## Verdict T5
1. **No alpha in [0,1] and no class-based mu makes the provable sorter drop exceed the checker cost per key-bit.** Provable c_alpha = 1+2alpha <= 3 (alpha=1 is also the Lean theorem) against checker 2..5; the largest margin, at alpha=1, is still -2 per key-bit asymptotically (3 vs 5-1/w). Weights only discount the dying gates (the tight case has two inverters among its three deaths) and discount the checker much less (the checker is almost all two-input gates; only the inverter-rich variant D profits, and only for alpha<~1/2).
2. For SIZE (the actual goal) weights cannot help at all: mu_alpha <= mu_1 = M pointwise, so any bound proved for mu_alpha is a bound for M, and c_alpha increases with alpha; alpha=1 is the best choice. The checker's real size is what it is; the mu-cost of the checker never enters a size separation (only in a weighted-cost model with inverters cheaper, where the comparison above applies and is negative).
3. The obstruction is not the measure but the number of PROVED deaths per bit: 3. The data show actual per-bit mu drops of 4..7 (minimum), per-key-bit 7..13, i.e. above the 5 needed, but the excess comes from merges (cut_stack.md Part 3 shows 33-44% of inverter-consumers merge and the rest survive; no pigeonhole forces a merge) and from additional deaths of types D4/D5 that are not forced by `three_deaths`. A weighted measure would need a second forced death class that is heavy (a two-input gate), which the tight case (mo inverter, t two-input, d = ~x) does not provide.

## 4. T6: two keys' top bits fixed simultaneously (`two_keys.py`, `two_keys_out.txt`) [meas]
x_{i,0}:=a, x_{j,0}:=b for every pair i<j, every (a,b), every circuit: 1644 instances ((3,2) 204, (3,3) 216, (4,2) 624, (4,3) 600). "strict deaths" = distinct non-atom members that become constant/positive literal (Lean `Dies`); "merge drop" = |S|-|S'| in M (deaths + merges); mu0 = class-measure drop. Target: 10 (= 5 per bit, the checker).

| consts (a,b) | strict deaths min / median | merge drop (M) min / median | mu_0 drop min / median |
|---|---|---|---|
| (0,0) | 12 / 23 | 15 / 34 | 17 / 32 |
| (0,1) | 11 / 21 | 17 / 36 | 20 / 34 |
| (1,0) | 7 / 22 | 15 / 37 | 19 / 33 |
| (1,1) | 4 / 15 | 15 / 32 | 18 / 32 |
| all | 4 / 21 | 15 / 34.5 | 17 / 33 |

* **With merges counted: min 15 over all 1644 instances (never below 10; per cell minima 15 / 16 / 15 / 17 for (3,2),(3,3),(4,2),(4,3)); with strict deaths only: min 11 whenever a=0 (the pairs (0,0),(0,1)), but 7 and 4 for (1,0) and (1,1)** (95 of 1644 instances below 10, all with a=1, i.e. the smaller-index key's top bit set to 1; readers of x:=1 become inverters instead of dying, so only the outputs and little else die; min instances: (3,3) net_std keys 0,1 (1,1): 6 deaths = 2 OUT + 4 OTH; (4,3) net_ins keys 2,3 (1,1): 4 = 2 OUT + 2 OTH).
* Death classes (all instances, 39,223 deaths total): OTH 25698, RD 7063 (readers of the two fixed variables), OUT 3288 (the two forced outputs: exactly 2 per instance), FAN 3174 (fan-ins of the forced output gates). At the instances with strict deaths <= min+1: mostly OTH (deaths propagated deeper) plus the 2 OUT; RD and FAN are rare there. With a=0 the readers of x_i die (NAND(0,.)=1), which is why those cases are >= 11; (1,0) is lower (min 7) because only the readers of x_j die.
* Pair vs single: strict deaths of (x_i:=0, x_j:=0) are always >= the union of the two single-bit death sets (never fewer, [meas] `pair>=union always: True`), by at least 1 in the worst instance; min single = 3 (the Lean number); min pair = 12, so the pair restriction is not merely the sum-or-union of two single-bit restrictions: deaths that need both bits (the two forced outputs and the gates between them) add on top of the union.
* Verdict T6: on the pools a simultaneous (0,0) or (0,1) restriction of two top bits (a=0) kills >= 11-12 gates with no merges and >= 15 with merges, above the 10 needed to beat the checker. This is [meas] only; there is no Lean lemma for two simultaneous bits (the Lean per-bit lemma restricts one variable of an n-key family, and the family after the first restriction is not a sorter family of fewer keys). The (1,*) cases show why a proof would have to use the 0 side: the restriction x:=1 kills only the forced outputs and propagated functions (4..7).

## Reproduce
`cd weighted_mu; python3 dump_pool.py; python3 sorter_drop.py; python3 tight_case.py; python3 checker_mu.py; python3 checker_limit.py; python3 tables.py; python3 two_keys.py`; SAT: `python3 sat_mu.py check n w smin smax [timeout]`, `python3 sat_noinv.py n w s`. `wmu.py` is the measure; truth tables are Python ints (N<=12).
