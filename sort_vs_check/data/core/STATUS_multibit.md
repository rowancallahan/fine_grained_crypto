# Multi-bit status (three keys, goal SORT(3,w) > 8w-5)

Two parts: (a) k-bit width steps; (b) positions and (c) checker jobs. Each part opens with its own 5-line summary.


1. Needed, exactly: a k-bit step must give g >= 8k (or 8k+e paired with e one-bit 7-steps); any
   constant loss per step is fatal because the base margin is only 1 (at (w,B) = (3,20)).
2. Proved (`SortVsCheck/MultiStep.lean`): the arithmetic (`KStepFrom`, chain/floor composition,
   `strictSeparation_three_of_kStep`, `..._plus_one`, `chain_loss_bound`, `kStep_block`).
3. k = 2 does not escape the loss: the A,C double-two-bit residual at w = 1 has exact minimum
   9 = SORT(3,1) + 3, not 6 + 4; so four fixings at the proved 3 kills give 12 + 9 = 21 = 6 + 15.
4. Verdict: no provable k-bit step with g >= 8k. Missing lemma `TwoStepOpen` (= `WidthStep2 3 16`),
   decomposed as `TwoLevelLossOpen` (4 fixings lose >= 13) + `TwoLevelResidualOpen` (+3).
5. Obstacles: O1/O2 (crux), O3 (per-fixing kills cap at 3); line added in OBSTACLES.md.

## (a) k-bit steps

### What is needed (Lean: `SortVsCheck/MultiStep.lean`)
Checker for three keys: 8w - 5. Separation at width W needs B(W) > 8W - 5. Base margins:
(1,6): 3, (2,12): 1, (3,20): 1. A chain of steps (k_i, g_i) from base (w, B) separates at
W = w + sum k_i iff 8W < B + sum g_i + 5, i.e. net deficit sum(8 k_i - g_i) < B + 5 - 8w
(`strictSeparation_three_of_chain`, `chain_sep_iff_deficit`).
- Constant loss c >= 1 per step: need 8w + c*m < B + 5 for m steps (`chain_loss_bound`); a chain of
  length >= B + 5 never separates (`chain_too_long`). Growing k does not help: it only lowers m.
- g >= 8k from w0: every width >= w0 separates, given bases above the checker at the k widths
  w0..w0+k-1 (`strictSeparation_three_of_kStep`); here w0 = 2, k = 2, g = 16, bases 12, 20
  (`strictSeparation_three_of_twoStepOpen'`).
- g >= 8k + 1: all large widths, any base (`strictSeparation_three_of_kStep_plus_one`, threshold
  w0 + k*8*(w0+k)).
- 8k + e together with e proved one-bit 7-steps is a clean 8-per-bit block (`kStep_block`).
- Proved one-bit 7 gives KStep 3 k (7k) (`kStep_seven`), deficit k. A k-step must beat it by k.
- `KStep n 1/2/3 c` are `WidthStep`, `WidthStep2`, `WidthStep3` (repo's existing names).

### k = 2 on the double-zero residual (SAT, `data/chain27/resid_sat.py`, exact gate minimum)
Restriction: zero the top two bits of keys A and C (4 fixings), residual on the third key and low bits.
| width | fixed | inputs | min residual N | SORT(3,w-2) | extra |
|---|---|---|---|---|---|
| 2 (one level, Four8) | A1=C1=0 | 4 | 8 (G<=7 UNSAT, 8 SAT) | 6 | +2 |
| 3 (two levels) | A1=A2=C1=C2=0 | 5 | 9 (G<=8 UNSAT incl. G=3..5, 9 SAT, 18 s) | 6 | +3 |
| 3 | A1=A2=C1=0 (3 fixings) | 6 | >= 10 (G<=9 UNSAT; G=10 not finished in 120 s) | 6 | >= +4 |
So the one-bit mux extra 2 does not double: two levels at once give +3. With the proved 3 kills
per fixing: 4*3 + 9 = 21 = B(3,1) + 15 < 22, which is B(3,1) + 16. The needed lemma is a fifth-through
-thirteenth kill: the four fixings must lose >= 13 (average 3.25), beyond the proved >= 3 each, or a
different two-bit restriction. The mask question: a mask hiding the top bit must still be read at
level 2, but the data say this does not buy the missing class in the residual; if anything the
second-level kills are smaller (WIDTHS.md: "2 first-reader kills" for A2=C2=0 after A1=C1=0).

### Known circuits (`data/core/multibit_loss.py`, `data/machine/circuits/sort_3_w.json`)
Loss = N(circuit) - N(circuit restricted, top k bits of all three keys = c), maximised over c.
| w | N | k=1 | k=2 | k=3 | 8k |
|---|---|---|---|---|---|
| 2 | 27 | 18 | 27 | | 8, 16 |
| 3 | 51 | 21 | 39 | 51 | 8, 16, 24 |
| 4 | 72 | 21 | 42 | 60 | 8, 16, 24 |
Far above 8k because these circuits (27, 51, 72 gates against proved lower bounds 14, 20) are
loose; the restriction of a loose circuit says nothing about the minimum. Not evidence either way.

### Verdict
No k-bit step with g >= 8k is provable here. Exact missing lemma for k = 2: `TwoStepOpen`
(= `WidthStep2 3 16`), via `TwoLevelLossOpen` (loss >= 13 on four fixings) and
`TwoLevelResidualOpen` (residual >= B + 3; true at w = 1 by SAT). `twoStepOpen_of_loss_residual`
proves they imply it. Blocking: O1/O2 (a gate that merges the third key's top with lower-bit
sorting) and O3 (per-fixing kills cap at 3).

---

Summary (5 lines):
1. (b) A position-counting family F_p ("alive under rho_p, trivial under every later rho_q") is disjoint by construction, so the 85% overlap of `adversary_pq` is not the issue; but it is just the per-layer drop again (O3) and its lower bound |F_p| >= 8 needs a direct sum over slices (O1a) plus control of masked later-alive gates (O2). No counting proof.
2. Strict disjointness (trivial under all q != p) fails: 12 classes at p=0, 0 at every other p in all measured circuits; the routing slice for layer i is the same gates for every p < i.
3. (c) Per layer the checker costs exactly 8 classes (class drop 19 -> 11 -> 3 when all three tops are zeroed); the proved sorter step is 6 + 1, i.e. two tops zeroed (>=3 kills each) plus a residual extra of 1; target 8 = 6 + 2.
4. The uncounted job is the second extra class of the two-top-zero residual. Four8 (all 474 optimal circuits): kills + projection excess = 2 always, either 2 readers (10) or 1 reader + one XOR-masked helper class alive under both t=0 and t=1 (464). That helper is invisible to kill counting.
5. No Lean proved; all evidence is search/measurement (`data/core/`, outputs in `positions_out.txt`, `resid_min_t1.log`). Obstacles: O1a, O2, O3, O6.

## (b) positions and (c) checker jobs

### (b) Counting over first-difference positions: exact formulation

Keys a,b,c in {0,1}^w, bit 0 most significant. For a circuit S (output cone) and restrictions {rho_p}, p = 0..w-1 plus rho_inf (all higher bits identified / constant):

* rho_p^{C}: bits < p of all three keys := 0 (constants; nested).
* rho_p^{I3}: bits < p of keys b,c := bits of a (identification; nested).
* rho_p^{D1}: x=y=z above p (identified), x_p = 0, y_p = 1, z_p free, bits > p free; 6 roles (x,y); a role is a choice of which keys play the pair. Not nested.
* rho_p^{D2}: only the pair x,y identified above p, differing at p; z entirely free.

Gate g is trivial under rho if its restriction is a constant or a literal (+-free variable); alive otherwise.

    F_p  = { g : alive under rho_p, trivial under every rho_q, q > p (any role) }       (F^later)
    F_p* = { g : alive under rho_p, trivial under every rho_q, q != p }                 (F^strict)

Lemma (proved on paper, trivial): the F_p are pairwise disjoint (F_p alive at p, F_q for q>p trivial at p... precisely a gate in F_p is trivial under rho_q for q>p, a gate in F_q is alive under rho_q), and sum_p |classes_{rho_p}(F_p)| <= N(S) because distinct restricted classes come from distinct gates. So SORT(3,w) >= sum_p c_p with c_p the number of restricted classes in F_p. Needed: c_p >= 8 for all p up to a constant number of end positions.

What differs from `adversary_pq` (overlap 4 to 6.7x): that attempt summed alive sets over all (p,q). Here each gate is assigned once, to its last alive position, so there is no overlap to repair. What it costs: the lower bound for c_p is no longer the complexity C(R_p) of the residual (alive count under rho_p) but C(R_p) minus the later-alive gates inside it, and nothing bounds those from above.

Measured (`positions.py`, best role per p; classes under rho_p; "need" = 8w-4):

| circuit | fam | c_p for p = 0,1,.. (F^later) | sum | F^strict c_p |
|---|---|---|---|---|
| sort_3_2 (27) | C / I3 | 15, 9 | 24 | 15, 0 |
| sort_3_2 | D1 | 10, 0 | 10 | 10, 0 |
| N50 (w=3, 50) | C | 12, 20, 12 | 44 | 12, 0, 0 |
| N50 | D1 | 12, 13, 0 | 25 | 12, 0, 0 |
| sort_3_3 (51) | D1 | 12, 15, 0 | 27 | 12, 0, 0 |
| N72 (w=4, 72) | C | 12, 15, 17, 12 | 56 | 12, 0, 0, 0 |
| N72 | D1 | 12, 13, 15, 0 | 40 | 12, 0, 0, 0 |
| any | D2 | 0, 1, 1, ... | 1-3 | 0 |

Readings:
1. Nested families (C, I3): F^later is exactly the telescoping per-layer drop N(rho_p) - N(rho_{p+1}). This is per-bit counting (O3), no new content. The drops here (12 to 20 per layer) are the sizes of non-optimal circuits (best known 27, 51, 72 vs bound 13, 20, 27), so they say nothing about whether 8 is forced. For comparison the checker has class drop exactly 8 per layer (below).
2. D1 (identification + a forced difference): F^later is non-empty at every p <= w-2 (10 to 15 classes), 0 at p = w-1. So the per-position structure exists, with an end effect of one position (the constant in 8w - c).
3. F^strict (the disjointness reason asked for, "a function in F_p is trivial under rho_q for all q != p") is 0 beyond p = 0. Reason: a gate alive at position p is alive at every earlier q < p, because rho_q identifies fewer bits. Routing slice i is the same gates for every p < i (`adversary_pq.md` Step 7). So there is no position-private set of functions; sharing across positions is real (O1a), measured 100% on all circuits.
4. D2 (z free) leaves F^later empty: everything stays alive under later restrictions that do not constrain z (O2 masking by free key).

Sharpest exact piece (`resid_min.py`, SAT, 2-min cap): the D1 residual with t = 1 low bit per key (inputs z_0, x_1, y_1, z_1; outputs the three sorted keys) needs between 7 and 8 gates: k <= 6 UNSAT, k = 7 timed out at 115 s, k = 8, 9, 10 SAT. The t = 2 residual (7 inputs) is undecided (k = 7 UNSAT, 12 to 24 not decided in 2 min each). So I cannot yet read off the increment C(t=2) - C(t=1), which is the per-position quantity a counting proof would have to bound below by 8. The adversary SAT facts stand: single 3-way routing slice with all selector functions free is >= 8 (<= 7 UNSAT), <= 9; k = 8 undecided again in 120 s (`slice.py free 8 8`).

Statement of the gap (b): the counting scheme reduces to the two lemmas
* (A, direct sum) every circuit has >= C(R_p) alive gates under rho_p, with C(R_p) >= 8(w-p-1) + const. Plausible, unproved (single slice proved >= 8 by SAT only).
* (B, no later-alive inside) the later-alive gates (trivial at later q, so counted in F_q' for q' > p, or alive at some later q) are at most C(R_p) - 8. Equivalent to the per-position drop >= 8. This is the open step; masked readers survive identification (O2), and under D2 or a nested family it is exactly the open width step.

Verdict (b): the position/selector structure is real (D1 F^later at least 10 classes per position on known circuits) but the counting argument does not escape O1a, O2, O3. It becomes a proof only given (B), which is the width step itself. Nothing new proved.

### (c) Per-bit jobs, checker versus sorter

Checker per layer (check_3_3, check_3_4 from `data/machine/circuits`): zeroing all three tops drops N from 19 to 11 and 27 to 19 (class drop 8 each; only 2 of those are trivial-kills, the other 6 are merges, i.e. class counting must be used, not the trivial test; this is why `N` counts classes). Jobs per pair per bit: xor of the two key bits, equal-so-far update, less-than update, ... 4 per adjacent pair, 2 pairs, + 1 combine = 8w - 5.

Sorter jobs per layer (a comparison-style sorter; a non-comparison sorter may merge them, O5):
1. J1 three output bits (min, median, max of the layer): all non-trivial; die when tops are fixed.
2. J2 order state: equal-so-far and less-than updates for the pairs that decide routing (3 pairs for a full order, vs the checker's 2).
3. J3 routing: three muxes of the three bits by the selectors; a single slice with free selectors costs >= 8 classes of which 3 are the outputs (`slice.py`).
Per layer the checker needs 8; J1 + J3 alone already match that when selectors are free, and J2 is extra, which is why 8 is expected to be beaten (this is O1d: moving and ranking would have to be shown not to share).

What the +7 proof counts (read from `AstraMuxStep.lean`, `KeyZero.lean`): layer step B(w+2) >= B(w+1) + 6 + e, where 6 = two zeroed tops of different keys, each losing >= 3 classes (`twoTopZeroW_loss`), and e = extra classes of the double-zero residual over a 3-key sorter of w+1 bits, proved e >= 1 always and e = 2 when the last top is unmasked. Target 8 needs e = 2 always. So jobs counted: J1 (outputs) and the readers of two tops, plus one class for the third top. Uncounted: the second class attached to the third top bit when it is masked.

Small example (`four8_mask.py`, repeating `enum8.py`: 474 optimal 8-gate Four8 circuits, all re-enumerated here):
* Four8 has inputs t,a,b,c; with t := 0 it is the 3-sorter of (a,b,c) whose optimum is 6 classes. The sum is 8 = 6 + 2, with e = 2 for every one of the 474.
* 464 circuits read t once by an AND-type gate (kill at t := 0: 1) and have a t := 0 projection of 7 classes (one over optimal); 10 circuits read t twice (2 kills) and have an optimal 6-class projection. In all 474: kills + (projection - 6) = 2.
* Example circuit (`data/chain27/v1_8_solution.txt`): g4 = b|c, g5 = ~t & g4 (the t-reader, merges with g4 at t=0, constant at t=1), g6 = a|g5 (OR3 at t=0, literal a at t=1), g7 = g4 xor g6, g8 = a xor g7, g9 = bc, g10 = g8|g9 (MAJ), g11 = g8&g9 (AND3). g7 is the specific uncounted function: at t=0 it is a & ~(b|c), at t=1 it is a xor (b|c); non-trivial under both restrictions, so neither kills it, and an optimal 3-sorter does not need it (a&(b|c) takes one AND). It is the XOR-masked carrier of the t-dependence (O2). g8 is likewise non-trivial for both (a&(b|c) at t=0, b|c, a merge with g4, at t=1).
* Hence "t := 0 projection is a 3-sorter (>= 6) plus the reader dies (>= 1)" gives 7; the 8th class is exactly the masked helper (O2), or a second reader in the other 10 circuits.
Same pattern one width up: Five13 = SORT(3,1) 6 + 7 (SAT; see `data/chain27/WIDTHS.md`): the 7 are q, r and five helpers; the two controls y, B each need a reader and the routing by (y,B) needs the five helpers. At the next step the open lemma is the same two-class statement MuxLowerOpen for all w (O2, O6).

Verdict (c): the gap is not a missing per-bit count of readers (J1, J3) but the mask helper of the last top. In every Four8 optimum the 8th class is either a second reader or a helper alive at both t = 0 and t = 1; no kill count sees it. A proof must show: kills + (projection excess) >= 2, a trade-off lemma "if the reader is the only gate killed, the projection is not optimal". Verified for all 474 Four8 optima; unproved beyond Four8. At Five (w=1) it holds by SAT only.

### Side observation
`data/machine/circuits/check_3_2.json` has 9 gates (below 8w-5 = 11); the B2 checker with all 16 operations is smaller at w=2. For w = 3, 4 it equals 8w-5. Does not affect the target (8w-5 stays an upper bound).

### Files
* `positions.py CIRC FAM` (C, I3, D1, D2): F^later / F^strict counts.
* `jobs.py CIRC...`: per-layer support histogram and top-zero class drop.
* `resid_min.py t kmin kmax`: SAT minimum for the D1 residual; log in `resid_min_t1.log`.
* `four8_mask.py`: masked helper in the Four8 optimum.
* `positions_out.txt`: output of all of the above.
