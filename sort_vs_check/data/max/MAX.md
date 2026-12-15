# MAX(n,w) vs the checker (data only)

MAX(n,w): n keys of w bits (key i bit j at input i*w+j, bit 0 = MSB), w outputs = the max key. Every sorter contains it (top key),
so SORT >= MAX. Bases: B2 = all 16 binary ops, every gate counts, no negated outputs; NAND = 2-input NAND (NOT = NAND(x,x)).
All circuits below are verified by simulation against the spec (exhaustive for nw<=14, 20000 random rows above).

## Files
- `maxsat.py`   exact SAT synthesis of MAX (cadical153; selector encoding, f(0,0)=0 normalisation for B2, every gate/input used, colex symmetry); CEGAR over truth-table rows; 120 s cap via subprocess.
- `driver.py`, `results.jsonl`, `d*.log`  ascending size search (UNSAT run until first SAT/TIMEOUT); `results.jsonl` is the raw record (SAT rows carry the circuit).
- `cellsat.py`, `slice2.py`, `slicen.py`, `assemble.py`  SAT-minimal one-bit slice cells of the bit-serial MSB-first circuit (state + n key bits -> max bit + next state) and assembly into full circuits (`sliced_*.json`).
- `constructions.py` (elim = bit-serial elimination with dead flags, tourn = Sergeev-style max-of-two tournament; `constructions.json`), `chain.py` (chain of n-1 SAT-slice max-of-two cells; `chain.json`).
- `table.py` -> `table.json` (intervals), `circuits.json` (best verified circuit per cell/basis, re-verified on build).
- `kills.py`, `kills.jsonl`  key-fix gate-elimination statistics on all (<=40) optimal circuits.

## 1. SAT minima of MAX(n,w)   [L = proved lower bound (all smaller sizes UNSAT), U = verified circuit; exact where L=U]
cell | B2 MAX | B2 checker | NAND MAX | NAND checker | NAND sorter | B2 sorter
--- | --- | --- | --- | --- | --- | ---
(2,1) | 1 | 1 | 3 | 2 | 5 | 2
(3,1) | 2 | 3 | 6 | 5 | 11 | 6
(4,1) | 3 | 5 | 9 | 8 | [14,25] | 10
(5,1) | 4 | 7 | 12 | 11 | [?,45] | [12,16]
(6,1) | 5 | 9 | [13,15] | 14 (formula 3n-4) | | 
(2,2) | **6** | 5 | **7** | 7 | 13 | 9
(3,2) | [8,10] | [8,9] | [13,15] | [12,16] | [15,57] | [12,27]
(4,2) | [8,14] | <=17 | [12,22] | <=25 | | 
(2,3) | [9,13] | 9 | **[13,15]** | 12 | [14,30] | [11,18]
(2,4) | [9,20] | [7,13] | [13,22] | [12,17] | [14,41] | [15,25]
Checker/sorter columns copied from `../nand/NAND.md` (formulas for cells absent there). Solver cap 120 s per call; TIMEOUT sizes: b2 (2,3) s=9..13, (3,2) s=8..9, (4,2) s=8..9;
nand (2,3) s=13, (3,2) s=13, (2,4) s=13, (4,2) s=12, (6,1) s=13+. (2,5),(3,3) not attempted beyond constructions: B2 [?,27] , [?,21]; NAND [?,29], [?,30].
Facts: B2 MAX_n,1 = OR_n = n-1; NAND OR_n = 3n-3 exact for n<=5 (checker 3n-4: MAX is checker+1 for every n at w=1 in NAND).
(2,2): NAND MAX = checker = 7; B2 MAX 6 = checker+1. NAND (2,3): UNSAT up to 12 so MAX >= 13 > 12 = checker (exact, NAND.md).
Optimal B2 (2,2): out0=a0|b0; ba=~a0&b0, ab=a0&~b0; out1=(a1&~ba)|(b1&~ab) (6 gates).

## 2. Constructions (explicit, verified), multiplied out
Checker: B2 (n-1)(4w-3)+(n-2) = 4(n-1)w - 2n - ... : n=2: 4w-3; n=3: 8w-5; n=4: 12w-7; n=5: 16w-9. NAND (n-1)(5w-3)+2(n-2): n=2: 5w-3; n=3: 10w-4; n=4: 15w-5; n=5: 20w-6.
- **elim (B2)**: dead flags d_i; per bit j: t_i=k_ij&~d_i, m_j=OR t_i (output), d_i'=d_i|(m_j&~k_ij). Mid bit 4n-1 gates; first bit 2n-1, last bit 2n-1:
  **(4n-1)w - 4n** (w>=2): n=2: 7w-8; n=3: 11w-12; n=4: 15w-16; n=5: 19w-20; n=6: 23w-24. Per key-bit ~4-1/n (checker 4-4/n; 4 asymptotically in n for both).
- **Sergeev tournament (B2)**: LSB-first ripple z=[a>=b] (z'=z^(x&(a^z)), x=a^b; 4 gates/bit), out_j=b_j^(z&x_j), out_0=a_0|b_0: max-of-two **6w-3**; n-1 of them: **(n-1)(6w-3)** (n=3: 12w-6, n=4: 18w-9). Beats 7w-8 for w>5.
- **chain of SAT-slice max-of-two (B2)**: slice 7/bit exact over all 24 state codes (first 3, mid 7, last 3): max2 = 7w-8; chain (n-1)(7w-8) (not better than elim).
  Best B2 upper bounds used in the table: n=2 min(7w-8, 6w-3): 6,13,20,27,33; n>=3 elim.
- **chain of SAT-slice max-of-two (NAND)**: MSB-first, state in 2 bits (code EQ=3,A=1,B=2 optimal of 24), slice sizes first 5, mid **7**, last 3: max2 = **7w-6** (8,15,22,29,36 for w=2..6);
  chain **(n-1)(7w-6)** = 7(n-1)w - 6(n-1): n=3: 14w-12; n=4: 21w-18; n=5: 28w-24. Natural dead-flag n=3 slice is 14/bit (SAT-exact, 13 UNSAT) with first 11, last 9: 14w-8 (worse than chain).
- **elim (NAND, greedy polarity-tracking builder)**: (7n-3)w - 7n (n=2: 11w-14; n=3: 18w-21; n=4: 25w-28); better than chain only for tiny w (w=2: 7n-6 vs 8(n-1) at n>=?; (3,2): 15 vs 16, (4,2): 22 vs 24).
- Slice minima (bit-serial, one bit position): B2 n=2 mid 7 (exact, all codes); B2 n=3 natural-code mid >=10 (9 UNSAT, 392 s), 11 by elim; NAND n=2 7, n=3 natural-code 14.
  Per bit-position: B2 min(4n-1, 6(n-1)); NAND 7(n-1) vs checker B2 4(n-1), NAND 5(n-1).

## 3. Regime / slopes
Per bit position (coefficient of w), best known MAX upper vs checker: B2 n=2 6 vs 4; n=3 11 vs 8; n=4 15 vs 12; n large 4n-1 vs 4n-4 (gap 3, ratio->1).
NAND n=2 7 vs 5; n=3 14 vs 10; n=4 21 vs 15 (ratio 7/5 for all n). Totals: B2 MAX_U - checker = 3w-2n-1 (elim, so elim exceeds checker iff w > (2n+1)/3 : n=2 w>=2, n=3 w>=3, n=4 w>=4);
n=2: 6w-3 - (4w-3) = 2w.
**What is proved (lower bounds) vs only constructed:**
- NAND: MAX > checker is PROVED at w=1 for n=2..5 (3n-3 vs 3n-4) and at (2,3) (>=13 vs 12); equality at (2,2) (7=7). In constructions the slope per bit position is 7(n-1) vs 5(n-1) (w0 = 1 as soon as one counts the +1; constructed excess (n-1)(2w-3)+... : chain - checker = (n-1)(2w-3) - 2(n-2) ). Lower-bound slope is NOT established: L only reaches 13 at (2,3)/(2,4)/(3,2) (all 120 s timeouts at s=13).
- B2: MAX alone does NOT separate in the data: (2,1),(3,1),(4,1): MAX < checker; (2,2) 6>5 (proved); (2,3) [9,13] vs 9 (L=checker, undecided); (3,2) [8,10] vs [8,9]; (2,4),(4,2) undecided. Constructions exceed the checker for w>=3 (n=2) but no matching lower bound. So B2 MAX alone cannot be shown to beat the checker slope with this data (a better B2 MAX upper bound, e.g. 4w+O(1), would not be excluded by any UNSAT result here).

## 4. Key-fix kill data (key := 0^w, max of the rest remains)
Threshold to beat: 5w+1 (NAND), 4w-1 (B2). Kill = gates constant after substitution or dead; "+merge" also counts gates whose function on the subcube duplicates an earlier live wire (min over enumerated optimal circuits of the max over keys; <=40 circuits per cell, `kills.jsonl`):
cell | #circuits | kill | +merge | threshold
--- | --- | --- | --- | ---
NAND (2,1) s=3 | 3 | 1 | 2 | 6
NAND (3,1) s=6 | 40 | 1 | 2 | 6
NAND (4,1) s=9 | 40 | 1 | 3 | 6
NAND (2,2) s=7 | 2 | 3 | 5 | 11
B2 (2,1) | 1 | 0 | 1 | 3
B2 (3,1) | 3 | 0 | 1 | 3
B2 (4,1) | 15 | 0 | 1 | 3
B2 (2,2) s=6 | 17 | 3 | 6 | 7
So on the exactly optimal cells key-fix kills are far below the thresholds (max kill 3). On the constructed chains (not minimal, so only illustrative; max over keys, `chain.json`):
NAND chain n=2: kill 5w-6, +merge 6w-6 (w=2..6: 4,9,14,19,24 / 6,12,18,24,30) vs 5w+1: reaches it only with merge, w>=7; B2 n=2 (7w-8 slice): kill 5w-7, +merge 6w-6 vs 4w-1: kill reaches it at w>=6, merge at w>=3.
n>=3 chains: kill is that of one max2 cell only (first stage) for the keys fixed there; other keys kill about 3-4 (w=2).
Reading: key-step gate elimination is not available as a lower-bound tool for MAX at these sizes (kills 1..3 vs thresholds 6..11 on minimum circuits); the chain kills equal one cell, which exceeds the checker threshold only for w>=6 (B2) / w>=7 (NAND, merge).
