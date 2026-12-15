# Tricks: one gate serving both COMPARE and MOVE, and GLOBAL vs LOCAL for n >= 3 (2026-12-15)

Python + Markdown only (no Lean edits). Scripts (all in this directory): `tricks_lib.py` (circuit loader/simulator/verifier),
`tricks_show.py` (readable gate dumps), `tricks_verify.py` (identities, exhaustive), `tricks_share.py` -> `tricks_share.out`
(sharing accounting), `tricks_pairs.py` -> `tricks_pairs{,_canon}.{out,json}`, `tricks_table.py` -> `tricks_table.md`.
Gate notation: key a/b, bit 0 = MSB; `d_j = a_j xor b_j`, `gt_j = a_j & ~b_j`, `lt_j = ~a_j & b_j`.
Circuits used: `SmallCases.sort22` (9), `data/doubling/sort2_msb.json` (w=3: 17 gates, family 8w-7), `sort2_lsb.json` (7w-3),
`data/machine/circuits/sort_2_w.json` (9, 17, 24, ..., 7w-4 = 52/108/220 at w = 8/16/32; all verified as sorters), `sort31`/`sort41`,
NAND SAT circuits (origin/lead/k8-column `data/nand/results.jsonl`, sort(2,2) = 13).

## 1. Catalogue

"Saved" = gates saved against the independent composition CHECK(2,w) + ROUTE(2,w) = (4w-3) + (4w-2) = 8w-5 (CHECK by the ripple
checker, ROUTE = sorter given the comparison bit as a free input, d_j / e_j / min_j / max_j = 4 per bit below the top, 2 at the top).

| # | trick | gate-level example | saved | interior bits, w >= 3 | NAND |
|---|---|---|---|---|---|
| 1 | shared `d_j = a_j xor b_j` | machine `sort_2_4`: g1 = a1^b1 feeds the compare chain (g8 = g1 \| g6) AND the move mask (g15 = g1 & ~r, then min1 = a1^g15, max1 = b1^g15) | 1 per bit on bits 1..w-2, i.e. **w-2 total**. This is the only per-bit saving anywhere in the data | yes (that is where it lives) | no. XOR = 4 NAND; the NAND two-key sorter uses majority-carry compare (no d_j) and a 6-NAND swap cell per bit (side_matrix: 10w + c; k8-column: 11w - 3) |
| 2 | end-layer mux fusion | `sort22`: max1 = g3 \| g6 = (a1 & ~lt0) \| (b1 & ~gt0), min1 = d1 ^ max1. The top flags (g2 = lt0, g5 = gt0) are the compare state and the select of the last bit at once; no separate e_1, no state for bit 1 (verified, `tricks_verify.py`) | 2 at w = 2 (9 vs the 7w-3 = 11 family); 1 at w = 3 (17 vs 18); constant afterwards: **O(1)** | no: only the last layer has no consumer for its state | yes. SAT sort_NAND(2,2) = 13 vs 19 by construction: low bit is a mux driven directly by the top flags NAND(a0, NAND(a0,b0)) and NAND(b0, NAND(a0,b0)) (decoded from results.jsonl) |
| 3 | `max = a xor b xor min`, no d_j at all | 17-gate `sort2_msb`: g8 = min1; g9 = b1 ^ g8; max1 = g11 = a1 ^ g9; max2 = XNOR(a2, XNOR(b2, min2)) (g15, g16) | 1 at w = 3 (17 vs 18) but the family costs 8w-7, one MORE per bit than the 7w-4 family: **O(1) gain, -1 per bit** (sizes 9, 17, 25, 33, 41 for w = 2..6) | available, but loses per bit | unlikely: three XORs = 12 NAND; not found in SAT circuits |
| 4 | tie don't-care at the LSB | swap flag r need only be right when a != b, because e_j = d_j & ~r vanishes on ties; chain starts s_{w-1} = b_{w-1} (raw wire), s_j = ~gt_j & (d_j \| s_{j+1}). Compare cone of `sort_2_w` = 4w-4 gates against CHECK = 4w-3 (`tricks_share.out`: 8/12/28/60/124 at w = 3/4/8/16/32). Exhaustive check at w = 3 in `tricks_verify.py` | 1 (the whole of "cone = CHECK - 1"): **O(1)** | only at the LSB | yes, and bigger: NAND tester 5w-3 starts with a 2-gate cell (z = 1); AND-count sorter 2w-1 uses b as the LSB carry |
| 5 | raw-wire chain start | same circuits: `sort_2_4` g5 = OR(b3, d2) reads input b3 directly; 17-gate g4 = NOR(g1, a1), g5 = NOR(b1, g4) read raw a1, b1. Consequence of #4, not an extra saving: counted once | (in #4) | LSB / chain start only | yes (same as #4) |
| 6 | MSB shared gate (top AND/OR are order and position) | `sort_2_w`: top flag g6 = a0 & ~b0 is in the compare cone, min0 = a0 ^ g6 = a0 & b0 and max0 = b0 ^ g6 = a0 \| b0 are the two top outputs; `sort22` g0 = max0, g4 = b0 & ~g2 = min0, g5 = a0 ^ g4. Top layer = {AND, OR, lt, gt} = 4 gates = ROUTE top (2) + CHECK top (2) | **0 by count** (the PARTS.md "2 shared top gates" is function-level overlap, not gate savings: the saving of #2 is what the flags buy one layer down) | top layer only | yes (NAND(a0,b0) is carry start, AND = its inverter, and one XOR cell) |
| 7 | state updates reusing moved bits | 17-gate: g9 = b1 ^ min1 is both the XOR that produces max1 and the "lt so far" term of the state (g10 = lt0 \| g9); g7 = gt0 \| g6 likewise | included in #3 | per bit, but no net per-bit gain (family slope 8) | n/a |
| 8 | counting / threshold sorters at w = 1 | `sort31` (6), `sort41` (10): every gate is AND/OR of earlier ones, hence both the order test and an output bit. SORT(n,1) = 2, 6, 10 vs CHECK 2n-3; ROUTE_adj = 2, 6, [8,10]: sharing = CHECK + ROUTE - SORT = 1, 3, 3-5 | **~2n-3, i.e. all of the checker** (compare = move entirely) | no. Only the MSB layer of any sorter is a 1-bit sort (bucket.md "forced"); lower layers need state | yes: 5 NAND per comparator, SAT sort_NAND(3,1) = 11 |
| 9 | XOR-masked variants | swap mask e_j = d_j & ~r: ONE gate feeds min_j = a_j ^ e_j and max_j = b_j ^ e_j (3 move gates per bit instead of two 3-gate muxes); with #1, d_j is the common input of chain and mask | the 3-gates-per-bit move is the baseline of ROUTE (4w-2), not extra sharing. It matters for lower bounds: x ^ v masks survive every restriction (PARTS G6, thin_* adversarial rewrites min kill 5 / >= 8) | yes | no (XOR = 4); swap cell is SAT-minimal at 6/bit |
| 10 | bucket / indicator sorters | decode [key >= v], count by 1-bit sorts, emit by XOR of thresholds: the thresholds s_v[p] = [out_p >= v] are both order and position facts | none against the checker: per key ~ 10.9 * 2^w - 4w - 11 (B2) vs 4w - 2; wins over networks only for w = 1,2 (n >= 5), w = 3 (n >= 10) | no (indicators are not forced gate functions) | per key ~ 25 * 2^w |

Mechanism that is NOT in the list: a function-level overlap between the two-key sorter and the stored minimal checker is almost empty
(`tricks_share.out`: common non-literal function classes with the stored checker: 0 at w = 2, 2 at w = 3, 3 at w = 4; 0 for the 17-gate circuit).
Sharing in the accounting is "the sorter uses the same wire for two jobs inside its own cone", not "the sorter contains a checker".

## 2. Evidence on "total sharing <= 1 gate per bit + O(1)" for two keys

sharing(w) = CHECK(2,w) + ROUTE_adj(2,w) - SORT(2,w).

| w | SORT | CHECK | ROUTE | sharing | basis |
|---|---|---|---|---|---|
| 1 | 2 (exact) | 1 (exact) | 2 (exact) | 1 | PARTS.md |
| 2 | 9 (exact) | 5 (exact) | 6 (exact) | 2 | PARTS.md |
| 3 | [11,17] | 9 | [9,10] (10: SAT in this run, route.py 2 3 10 adj; 9: not decided in the 9 min cap; 8 UNSAT before) | >= 9+9-17 = 1; 2 if ROUTE = 10, SORT = 17 | constructions + PARTS |
| 4..8 | <= 7w-4 (24, 31, 38, 45, 52; 24 and 52 stored) | 4w-3 (constructions) | <= 4w-2 | w-1 for the constructions | `tricks_share.out` |

Structure of the constructions (machine `sort_2_w`, w >= 3): compare cone = 4w-4, move-only = 3w, so 7w-4. CHECK + ROUTE - SORT = w-1 splits as
1 (tie/LSB, trick 4) + (w-2) (shared d_j on bits 1..w-2, trick 1) with d_{w-1} only in the move and d_0 only in the compare. Everything else
(top AND/OR vs flags, end-layer fusion for w = 2, msb state reuse for the 17) moves the O(1) term only.

Reading:
- For the explicit constructions sharing(w) = w - 1 exactly: slope 1 per bit, constant term -1. Consistent with "<= 1 per bit + O(1)", and tight in the sense that
  the one per-bit sharing mechanism (d_j) is used on every bit it can be.
- The only competing family (msb, no d_j) has sharing slope 0 (8 gates per bit): it spends the d_j saving to buy the O(1) gain of tricks 3 and 7. No family in the data
  combines both, and no family has per-bit slope below 7. The 275 layer-classified families give 7 per layer (T/D/C/M = 2/1/3/1: 2 outputs + 1 d + 3 chain + 1 enable)
  and never fewer than 6 at the last peeled layer (layerclass_*). The thin-case data gives top-layer kill >= 5/6 with no kill-4 family.
- It is NOT a proof: it is an inference from SORT(2,w) >= 7w - O(1), which the data supports (SAT: exact at w <= 2, construction 7w-4 for w <= 32, annealing found nothing below)
  but which is unproved above w = 2 ([11,17] at w = 3). If some family had slope 6, sharing would be 2 per bit; that is the thing to look for. The w = 1 and NAND data show the other regime:
  at w = 1 sharing is ~ the whole checker (O(n), counting sorters), so the claim is a statement about w >= 3 interiors, not about the top layer.
- NAND: one SAT point. sort_NAND(2,2) = 13, CHECK_NAND 7, the 6-NAND swap cell per bit gives ROUTE_NAND <= 11 (5 for the top AND/OR, 6 for bit 1; an upper bound only),
  so sharing_NAND(2,2) >= 7 + (ROUTE unknown) - 13: not computable from the data. The ratio NAND sorter/checker (2.2 at n = 2) shows less compare/move overlap per bit in absolute terms: 11w-3 construction vs 5w-3.

## 3. GLOBAL vs LOCAL, n >= 3 (pair restrictions)

Method (`tricks_pairs.py`): for an input pair (i,j) restrict the other n-2 keys to constants all-0 or all-1; with t zeros the pair occupies output slots (t, t+1).
A gate "survives" if its restricted function is non-constant, not a literal, and the first of its class up to complement. A_ij = union over assignments of the survivors.
Two variants: **canonical** = keys with index < i set to 0, index > j set to 1, keys strictly between i and j either (so an adjacent pair has exactly one restriction: the sorted-input picture a checker lives in);
**all** = every assignment of the other keys. Adjacent = pairs (i, i+1) of INPUT indices. "Dead in adjacent" = survives in A_ij but in no A_{i',i'+1}.
Caveat on the data: every stored n >= 3 circuit with w >= 2 is a network of the optimal two-key sorter (27/51/72 = 3 * (9, 17, 24) at n = 3; 45/85/120 = 5 * (9, 17, 24) at n = 4); sort41 / net5_9 are w = 1 networks; sort_5_1 (16), sort_6_1 (22), sort_5_2 (68) are counting/bucket-style. So the table measures network topology, not freedom of a non-network optimum (SORT(3,2) = [12,27] is not settled).

| circuit | size | A_ij (canonical) | non-adjacent pairs: gates dead in all adjacent restrictions | union adj | union all | non-adj-only (canon) | non-adj-only (all assignments) | private sum | shared |
|---|---|---|---|---|---|---|---|---|---|
| sort31 | 6 | 12:2; 13:4; 23:2 | 13:2 | 4 | 6 | 2 (33%) | 0 | 4 | 2 |
| sort41 | 10 | 12:2; 13:2; 14:6; 23:2; 24:2; 34:2 | 13:2; 14:0; 24:2 | 6 | 10 | 4 (40%) | 4 | 4 | 6 |
| net5_9 (w=1) | 18 | 12:2; 13:4; 14:8; 15:10; 23:2; 24:4; 25:6; 34:2; 35:4; 45:2 | 13:2; 14:6; 15:8; 24:2; 25:4; 35:2 | 8 | 18 | 10 (56%) | 0 | 6 | 12 |
| sort_3_2 | 27 | 12:11; 13:19; 23:9 | 13:8 | 19 | 27 | 8 (30%) | 0 | 16 | 11 |
| sort_3_3 | 51 | 12:17; 13:34; 23:21 | 13:15 | 36 | 51 | 15 (29%) | 0 | 30 | 21 |
| sort_3_4 | 72 | 12:24; 13:48; 23:30 | 13:21 | 51 | 72 | 21 (29%) | 0 | 42 | 30 |
| sort_4_1 | 10 | 12:2; 13:4; 14:6; 23:2; 24:4; 34:2 | 13:2; 14:4; 24:2 | 6 | 10 | 4 (40%) | 0 | 4 | 6 |
| sort_4_2 | 45 | 12:11; 13:21; 14:29; 23:11; 24:19; 34:9 | 13:8; 14:16; 24:8 | 29 | 45 | 16 (36%) | 0 | 15 | 30 |
| sort_4_3 | 85 | 12:17; 13:34; 14:55; 23:21; 24:42; 34:21 | 13:15; 14:30; 24:15 | 55 | 85 | 30 (35%) | 0 | 28 | 57 |
| sort_4_4 | 120 | 12:24; 13:48; 14:78; 23:30; 24:60; 34:30 | 13:21; 14:42; 24:21 | 78 | 120 | 42 (35%) | 0 | 39 | 81 |
| sort_5_1 | 16 | (10 pairs, 3..8) | 13:1; 14:1; 15:3; 24:1; 25:2; 35:1 | 12 | 16 | 4 (25%) | 0 | 2 | 14 |
| sort_5_2 | 68 | (10 pairs, 17..38) | 13:3; 14:3; 15:9; 24:3; 25:6; 35:3 | 56 | 68 | 12 (18%) | 0 | 6 | 62 |
| sort_6_1 | 22 | (15 pairs, 2..8) | 13:1 .. 16:2 (10 non-adjacent pairs, 1-3 each) | 14 | 20 | 6 (27%) | 0 | 2 | 18 |

(Full per-pair tables with min/max over assignments: `tricks_pairs_canon.out`, `tricks_pairs.out`; n = 2 rows are trivial: all 9/17/24 gates survive.)

Scaling of the private counts:
- n = 3 (one non-adjacent pair): non-adjacent-only gates = 2, 8, 15, 21 for w = 1..4 = SORT(2,w) - (w-1) = 6w - 3 (w >= 3). The adjacent pairs' restrictions A_12 = 11, 17, 24 (one two-key sorter, +2 at w = 2).
- n = 4 (two extra comparators): 4, 16, 30, 42 = exactly 2 x the n = 3 numbers; n = 5 network w = 1: 10 of 18. Rule for networks: non-adjacent-only = (C(n) - (n-1)) * (SORT(2,w) - (w-1)); per bit 6 per extra comparator, against 4 per adjacent pair for the checker.
- Counting/bucket-style circuits (sort_5_1, sort_6_1, sort_5_2) have far smaller non-adjacent-only parts (25%, 27%, 18%), and private sums of 2 and 6: their gates are shared by almost all pairs.
- Private gates per pair in the canonical variant are zero for almost every pair (e.g. 12 / 13 / 23 for sort_3_w: 8/15/21, 8/15/21, 0): only the first comparators own gates; the partition is size = sum(private) + shared + none (none = 2 at sort_6_1, else 0).
  So "sorter >= sum over pairs of private + shared" holds with equality for any circuit, by construction: it carries no information until a lower bound on the private counts is available.

Interpretation. With ARBITRARY constants for the other keys every gate survives in some adjacent-pair restriction (non-adjacent-only = 0 for all but sort41), because setting a third key to an extreme constant routes the pair through the comparators of that key; locality is meaningful only for restrictions consistent with the input order, as in the canonical variant. There 18-56% of the sorter's gates (29-30% at n = 3, 35-36% at n = 4) survive only in restrictions of non-adjacent pairs, i.e. they are order information that a checker (adjacent pairs only) never needs; for network sorters this is (C(n) - (n-1)) two-key sorters minus about one gate per bit, so the global part is the dominant extra cost and grows linearly in w (6 per bit per extra comparator). Counting/bucket circuits for w = 1, 2 do the opposite: their gates are shared among all pairs, so the non-adjacent-only fraction falls to 18-27% and the private sum to 2-6, in line with "w = 1 sorting is routing" (PARTS.md). The data therefore supports "sorter >= checker + (extra comparators) * (6w - 3)" for networks and says nothing yet about non-network optima; the candidate inequality needs a lower bound on private counts for an arbitrary circuit, which no restriction here provides (the private counts of the adjacent pairs, 8/15/21, are themselves a two-key sorter minus w-1 shared gates).
