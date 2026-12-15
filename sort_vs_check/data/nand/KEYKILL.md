# Key-kill adversary for NAND sorters (data only)

Scripts (`keykill/`): `kklib.py` (truth tables, live pruning, classes, kill = M(S) - M(S|rho)), `anneal_kk.py` (rewire annealer with 10 spare gates,
outputs retargeted to equal-function wires, exact-sorter invariant, objective max-kill + 0.02 M, 100-110 s per run, 2 seeds per cell),
`analyze_kk.py` (per (key,side) death categories; reads the machine-motif seeds `data/machine/nand/circ_sort_*.json` from branch lead/machine-motif, path
hard-coded as `MM` at the top; plus `keykill/out/*.json`, the annealed circuits, format {n,w,gates:[[a,b]],outputs}). Output: `keykill/analyze_out.txt`.
Setup: n keys of w bits, bit 0 = MSB; M = distinct non-constant, non-literal (x, not x) functions among live gates; kill(k,c) = M(S) - M(S|key k := c^w)
(restrictions that are constant, literal or equal to another restriction do not count). Threshold per coordinator: a counterexample needs max over all 2n (key,side) <= 5w-2.
Seeds: all 15 machine-motif NAND sorter circuits per cell (batcher/insertion/bucket/annealed; (3,2) 38 gates ... (4,3) 128); 490 (circuit,key,side) measurements.

## 1. Result: no adversary, large margin
| cell | 5w-2 | 5w | min over seeds of max-kill | after annealing (max-kill, size) | min over seeds of the smallest kill over all (key,side) |
|---|---|---|---|---|---|
| (3,2) | 8 | 10 | 24 (38 gates) | 20 (39 gates, M=34) | 15 |
| (3,3) | 13 | 15 | 46 (77) | 41 (73, M=69) | 30 |
| (4,2) | 8 | 10 | 26 (65) | 22 (64, M=60) | 18 |
| (4,3) | 13 | 15 | 48 (127) | 46 (126, M=124) | 35 |
(3,1),(2,2) not rerun. Best max-kill is 2-3x 5w; even the smallest kill over every key and both sides in any circuit is 15/30/18/35 >= 1.5 x 5w,
so "kill >= 5w-1" holds in all data without adaptive choice. Annealing lowered the max only 5-15% (mostly by deleting gates; kill tracks M).
Monotonicity means only minimal circuits matter, but the search is heuristic (rewire annealing, no SAT window resynthesis in this run): evidence, not proof.

## 2. Death categories (exclusive, priority a,b,d,g,e,f,c; sum = kill, checked on all 490 measurements)
- a: output functions that become constant (the w bits of the rank-0 block under 0^w / rank-(n-1) block under 1^w).
- b: classes that are fan-ins of an a-gate and restrict to a constant (output NAND = 0 needs both fan-ins 1; = 1 needs one fan-in 0).
- d: classes depending only on the fixed key's bits (never occurred: no sorter member reads only one key).
- g: constant classes containing a gate that reads a fixed bit directly (NAND(0,y)=1; only side 0).
- e: other constants (reconvergence).
- f: classes collapsing to an atom.
- c: merges (m classes with one restriction lose m-1).

Min over circuits at the argmax-kill choice:
| cell | a | b | d | g | e | f | c | kill |
|---|---|---|---|---|---|---|---|---|
| (3,2) | 2 | 2 | 0 | 1 | 4 | 4 | 0 | 20 |
| (3,3) | 3 | 3 | 0 | 1 | 11 | 0 | 0 | 41 |
| (4,2) | 2 | 2 | 0 | 1 | 6 | 0 | 2 | 22 |
| (4,3) | 3 | 3 | 0 | 1 | 13 | 0 | 5 | 46 |
Over ALL (key,side) and circuits: a = w always; b min 0 (side 1, or fan-in is an input literal); d = 0; g min 0; e min 1/1/2/5; f, c min 0.
Per side (best key, min over circuits): side 0: a=w, b=w, g>=1, e>=4/11/6/16; side 1: a=w, b=w, e>=5/15/7/17, c>=7/14/8/18.
Forced with provable count: only a = w (rank-0 / rank-max output bits are distinct non-literal functions that become constant). b = w holds at the best choice in all data
but not for every choice. Category e (reconvergent constants) is 50-70% of the kill and no local argument forces it; a+b is only 2w of the needed >= 5w-1.

## 3. Candidate lemma and term tests
Lemma: for some key k and side c, kill >= a + b + (rest) with a = w (constant outputs), b = w (constant fan-ins of those output gates, choosing the side/key where
they are not input literals), rest >= 3w-1 from the first readers of the fixed bits (g, e) plus merges/atoms (f, c).
Data: a+b = 2w at argmax in every circuit; remaining >= 3w+... (total min 20/41/22/46 at argmax, 15/30/18/35 at any choice). Only e is large individually (min 4/11/6/13 at argmax),
so a proof needs a count for e (second-level fan-in constants of the b classes, i.e. depth-propagation of constants from the fixed bits through readers) or c; a and b alone give only 2w.
