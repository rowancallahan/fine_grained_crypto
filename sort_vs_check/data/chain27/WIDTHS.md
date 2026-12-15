# Three keys: the two-top-zero residual across widths

Route (`SortVsCheck/AstraMuxStep.lean`): `MuxResidualLower w 2` (fix two tops to zero at width w+2;
residual N ≥ B(w+1) + 2) gives the 8-class width step at width w+2.

| w | width | residual | needed | status |
|---|---|---|---|---|
| 0 | 2 | Four8: 4 inputs (t,a,b,c), 3 outputs | ≥ 8 = 6 + 2 | **Lean** (`four8`, Chain27Four.lean) |
| 1 | 3 | 7 inputs (Lean bridge: `Five13 → StrictSeparation 3 5`, Cell35Bridge.lean); Astra's reduction (A=C=0, ≥ 3 kills, paper argument) → 5 inputs (y,B,a,b,c), 5 outputs | 5-input ≥ 13 ⇒ 7-input ≥ 16 = 14 + 2 | **Five13 SAT-verified** (≤ 12 UNSAT), open in Lean |
| 2 | 4 | 10 inputs | ≥ B(3,3) + 2 | no reduction yet |

What each gives:
- w=1: `SortFamBound 3 3 22`, then +7+7 gives 36 at width 5, above the checker's 35. That is (3,5), Lean conditional `strictSeparation_three_five_of_mux : MuxResidualLower 1 2 → StrictSeparation 3 5` (`SortVsCheck/Cell35.lean`).
- (3,6) needs 44: 22 + 7·3 = 43, short by 1. With w=2 as well: 30 at width 4, 44 at width 6.

## w = 1: five-input residual (SAT only)
Function (Astra, `data/astra/muxsearch/README.md`): inputs y, B, a, b, c. Outputs:
- q = y&B
- r = ¬y&B
- the three low outputs:

| (y,B) | lows |
|---|---|
| (0,0) | AND3, MAJ, OR3 |
| (0,1) | a&c, a\|c, b |
| (1,0) | a&b, a\|b, c |
| (1,1) | a, b, c |

Encoder: `data/chain27/five_sat.py` (own encoder, independent of Astra's five.py; CaDiCaL 1.5.3 via python-sat). It counts gates = min N (one gate per class; outputs up to complement; literals free).

WLOG constraints:
- normal gates;
- nondegenerate gates;
- every gate read or an output;
- canonical order;
- `qr`: gates 0,1 are q, r read directly from y, B (any gate computing q can be replaced by one reading y, B; their pair is the lex-smallest, so canonical order keeps them first);
- `cube=K`: gate 2's input pair is fixed to pair number K (21 disjoint, exhaustive cases).

| size | result | command | time |
|---|---|---|---|
| 9 | UNSAT | `five_sat.py 9` (no qr) | 110 s |
| 9 | UNSAT | `five_sat.py 9 qr` | 4 s |
| 10 | UNSAT | `five_sat.py 10 qr` | 34 s |
| 11 | UNSAT | `cubes.sh 11 21 3 7000` (21 cubes, all UNSAT) | 17–70 s each |
| 12 | UNSAT | `cubes.sh 12 21 3 7000` (21 cubes, all UNSAT) | 102–2041 s each, total ≈ 3.8 h CPU |
| 13 | running (upper bound) | `five_sat.py 13 qr` | |

No DRAT/LRAT certificates are saved yet; python-sat's CaDiCaL binding does not emit them. Re-running with the standalone cadical/kissat binary plus drat-trim is the cleanup step.

## w = 0: structure of all optimal Four8 solutions (`enum8.py`, complete under the WLOG constraints)
474 optimal 8-gate solutions:
- **How t is read:** always through AND-type gates, never XOR-masked. 464 solutions read t once; 10 read it twice (both AND-type).
- **One t-reader (464):** the t := 0 projection has 7 classes, a suboptimal one-bit 3-sorter, and t := 0 kills 1. So 8 = 7 + 1.
- **Two t-readers (10):** the projection has 6 classes, an optimal 3-sorter, and t := 0 kills 2. So 8 = 6 + 2.
- **t := 1 projection:** 2 classes (386 solutions) or 3 (88).
- **The other operand of the t-reader:** an input in 272 solutions, a gate in 192, both in 10.
- **Pattern:** either the remaining top costs 2 direct readers, or it costs one reader plus an extra class in the t=0 part. The total is always 6 + 2.

## w = 2 (width 4, for (3,6)): out of SAT reach (O8)
- Needed: two-top-zero residual (10 inputs) N ≥ 24 = B(3,3) 22 + 2.
- After Astra's A1=C1=0 step (3 kills): R8 on (y, B1, A2, B2, C2, a, b, c) needs N ≥ 21. That is SORT(3,2) 14 + 7, the same "+7 from two controls" as Five13 = SORT(3,1) 6 + 7.
- Also fixing A2=C2=0 (2 first-reader kills) leaves R6 on (y, B1, B2, a, b, c), 7 nontrivial outputs, which needs N ≥ 19. R6 is Five with control B1∨B2 plus high outputs y&Bi, ¬y&Bi, so it probably costs well under 19; this route is likely dead.
- SAT runs, all inconclusive: `resid_sat.py 4 0.0=0,1.0=0,0.1=0,0.2=0,2.1=0,2.2=0 G` at G=16 and G=18 both timed out after 3000 s. `five_sat.py 13 qr` (exact minimum of Five) timed out after 7000 s.
- Candidate general lemma: "two control bits whose zero restriction leaves a 3-key sort of width w add ≥ 7 classes". It holds at w=1 by SAT (Five13). This is a form of MuxLowerOpen; it is not proved.

### Upper bounds for R8/R6 (does an R8 below 21 exist?)
`restrict_count.py` takes a known sorter circuit, restricts it, and counts the classes in the output cone:
- Five (width 3, A=C=0) from sort_3_3 (51 gates): 19 classes; Astra's hand construction has 15.
- R8 from sort_3_4 (72 gates): 40 classes.
- R6 from sort_3_4: 24 classes.

Key point: setting y = B1 = 0 turns R8 into SORT(3,2), so min N(R8) ≥ min N(SORT(3,2)), whose proved lower bound is 14. An R8 below 21 therefore needs a 3×2-sorter family below 21. The best known 3×2 sorter circuit has 27 gates (`data/machine/circuits/sort_3_2.json`). So every natural construction lands at ≥ 27. The route is neither refuted nor confirmed: the true SORT(3,2) minimum lies in [14, 27]. SAT for SORT(3,2) at 20 and 23 gates: see `sort32_*.log`.
