# NAND-only sorter vs checker (side statement, data only)

Model: every gate is a 2-input NAND, all gates count (NOT = NAND(x,x), 1 gate). Inputs free, no constant inputs
(a constant costs 2 gates). Outputs may be any wire (gate or input), as in the repo `Circuit` (inputs/outputs free,
size = gate count). Spec as in `Defs.lean`/`Margins.lean`: n keys of w bits, key i bit j at position i*w+j, bit 0 = MSB;
sorter outputs all n*w bits (keys ascending, output key 0 = min); checker outputs 1 iff keys non-decreasing.
Every circuit below was verified by exhaustive simulation (`nandsat.py: simulate`, `constructions.py: verify`).

## Files
- `nandsat.py`  exact synthesis, KKY-style SAT encoding specialised to NAND (gate = NAND(wj,wk), j<=k; selector vars,
  row-value vars, output selectors, every-gate-used, colex symmetry breaking). cadical153 via pysat.
- `driver.py`   ascending size search, 120 s cap per solver call; `results.jsonl`, `driver.log` are its raw output
  (circuits as gate lists: gate i has inputs [j,k], wire numbering inputs first).
- `cell.py`, `cell2.py`  min-NAND cells (ripple step, swap cell) by SAT.
- `constructions.py` explicit general-(n,w) constructions + verification (`constructions.json`).
- `kills.py` gate-elimination statistics (`kills.json`).  `nand_minima.json`: table for merging (L = largest UNSAT+1, U = verified circuit).

## 1/2. Matrix (L = proved lower bound, U = verified circuit; exact where L=U)
cell (n,w) | NAND check | NAND sort | sort-check margin | ratio sort/check | B2 check | B2 sort | NAND/B2 check, sort
--- | --- | --- | --- | --- | --- | --- | ---
(2,1) | 2 | 5 | 3 | 2.50 | 1 | 2 | 2.0, 2.5
(3,1) | 5 | 11 | 6 | 2.20 | 3 | 6 | 1.67, 1.83
(4,1) | 8 | [14,25] | [6,17] | [1.75,3.1] | 5 | 10 | 1.6, [1.4,2.5]
(5,1) | 11 | [?,45] | | | 7 | [12,16] | 1.57, -
(2,2) | 7 | 13 | 6 | 1.86 | 5 | 9 | 1.4, 1.44
(3,2) | [12,16] | [15,57] | | | [8,9] | [12,27] | 
(2,3) | 12 | [14,30] | [2,18] | [1.17,2.5] | 9 | [11,18] |
(2,4) | [12,17] | [14,41] | | | [7,13] | [15,25] |
Timeouts (120 s): check(3,2) at 13..16; sort(2,3) at 14+; sort(4,1) at 14+; check(2,4) at 12+; sort(2,4), sort(3,2) similarly.
(2,3) check and (2,4) upper bound: ripple formula 5w-3 below, tight for w<=3. NAND checkers exactly: check(n,1) = 2,5,8,11 = 3n-4 (n=2..5; L=U).
Note: other lead's table has nand_check (3,1)=6,(2,2)=8,(2,3)=14 and nand_sort (3,1)=14,(2,2)=18: all beaten here by exhaustive-verified
smaller circuits (check 5, 7, 12; sort 11, 13). Their (4,1) sort 22 and (5,1) 34 are unverified here; my verified network gives 25, 45.

## 3. Upper-bound constructions (explicit, verified)
- Ripple step: cell maj(~a,b,z) in 5 NANDs (SAT-minimal): g=NAND(b,z); h=NAND(a,g); i=NAND(b,h); j=NAND(z,h); z'=NAND(i,j). First (LSB) cell with z=1: g=NAND(a,b); z'=NAND(a,g) (2 gates).
  So a w-bit `a<=b` test costs **5w-3** (exact for w<=3 by SAT: 2,7,12).
- Checker chain: n-1 tests + AND of the flags (2 NAND per extra flag): **(n-1)(5w-3) + 2(n-2)**; best constants: 5 per bit per pair, i.e. per key ~5w-1, per bit ~5.
  Verified n<=6 (w<=4 where nw<=14). For w=1 SAT shows sharing does better: **3n-4** (n=2..5 exact), per key 3 vs the chain's 4.
  check(3,2): chain 16, SAT >= 12 (gap open under 2 min cap).
- Sorter: sorting network of 2-sorters. w=1: 5 NANDs per comparator (min=NOT NAND(a,b), max=NAND(~a,~b), optimal). w>1: tester 5w-3 + swap cell
  (6 NANDs/bit, SAT-minimal given s=[a<=b]) = **11w-3** per comparator. Total C(n)*(11w-3), C = network size.
  Per bit ~11 per comparator vs checker ~5 per pair: ratio >= 2.2 per comparator, and C(n) grows like n log n (or n log^2 n) vs n-1 pairs.
  SAT does better at small sizes: sort(2,2)=13 (vs 19 construction), so 11w-3 is not tight (SAT 2-sorter: 5, 13, [14,30]).

## 4. Gate elimination data (kills.py; circuits = all optimal circuits SAT enumerates, up to 40 per cell)
kill = gates constant on the subcube or dead afterwards; "+merge" additionally counts gates duplicating an earlier live wire.
min over circuits of max over restrictions:

cell | size | bit-fix kill (+merge) | key-fix (key:=0..0 / 1..1) kill (+merge) | column-fix (bit j of all keys) kill
--- | --- | --- | --- | ---
check(3,1) | 5 | 2 (4) | 2 (4) | 5
check(4,1) | 8 | 2 (4) | 2 (4) | 8
check(5,1) | 11 | 2 (3) | 2 (3) | 11
check(2,2) | 7 | 2 (3) | 7 | 3 (4)
sort(2,1) | 5 | 3 (4) | 3 (4) | 5
sort(3,1) | 11 | 4 (5) | 4 (5) | 11
sort(2,2) | 13 | 4 (6) | 9 (11) | 8

Checker per-key cost (w=1) is 3, per-bit-column cost (n=2) is 5. Reading:
- Key step n -> n-1 (w=1): sorter kill 4 (5 with merge) at n=3 vs checker step cost 3: kill >= cost+1 on the only measurable point (n=3). The checker's own
  kill is 2 (3 with merge) < its step cost 3 at n=4,5: gate elimination on single keys under-counts the checker; sorters' kill exceeds it by about 2x.
  Optimal sort(3,1)-sort(2,1) = 6, so true possible kill is 6; observed 4-5 in every optimal circuit.
- Column step w -> w-1 (n=2): sorter(2,2) kill 8 vs checker per-bit cost 5 (and checker kill 3-4): 8 >= 5+3.
- Bit-fix: min-any-kill over (bit,value) is 0..1, so "per bit" guarantees fail for the worst bit (some bit/value kills nothing in some optimal circuit); only max-over-choices is >0.
- Hypothesis "bit:=0 makes every NAND reading it constant 1": true (a NAND with a 0 input is 1), so kill >= fanout of the bit. But circuits with fanout 1 per bit
  and merges give kills only 2-4 total; no constant per-bit lower bound beyond "max over (bit,value)" of 2 (checker) / 3-4 (sorter) is visible. Small data only.
