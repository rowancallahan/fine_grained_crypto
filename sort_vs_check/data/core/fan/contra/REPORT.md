# contra: TopBlock2 through the masking mechanism

## Lean-verified (Contra.lean, compiled with `lake env lean`; no sorry/axiom/native_decide; axioms `[propext, Classical.choice, Quot.sound]`)

Notation at a tie vector (c0, c1), in a derivation `D`: `L0`, `L1` = gates lost under the single tie at
level 0 / level 1, `LB` = lost under the block tie, `JB = LB \ (L0 ∪ L1)` (joint part).

- `blk_comm`: the block tie equals "tie level 1 first, then level 0".
- `lost_comp`: lost under `e1` implies lost under `e1 ∘ e2`. `lost0_sub`, `lost1_sub`: `L0, L1 ⊆ LB`.
- `block_loss_eq`, `block_loss_tradeoff`: **block loss = |L0| + |L1| − |L0 ∩ L1| + |J|** (exact).
- `topBlock2_iff_overlapPaid : TopBlock2 ↔ OverlapPaid`, where `OverlapPaid` says: at some tie vector,
  in some derivation, `12 + |L0 ∩ L1| ≤ |L0| + |L1| + |J|`.
- `topBlock2_of_five_coincidence : TopFive01 → CoincidencePaid → TopBlock2`.
  `TopFive01` (hypothesis, NOT proved): each single tie at level 0 or 1 loses ≥ 5.
  `CoincidencePaid` (OPEN): at some tie vector `|L0 ∩ L1| + 2 ≤ (|L0|−5) + (|L1|−5) + |J|`.
- Mechanism lemmas:
  - `cross_gate`: a gate with one input constant under tie 0 and the other constant under tie 1
    (a1 ⊕ b0, a1 ⊕ [level-0 comparison]) is in `L0 ∩ L1` and dead under the block tie.
  - `reader_of_dead_joint`: a gate with a block-constant input that survives both single ties is in `J`.
  - `survivor_inputs_live`: a gate surviving both single ties has no input constant under either tie.

These are a trade-off form, not a proof of TopBlock2. The two reductions are bookkeeping
(inclusion–exclusion plus monotonicity of loss); the mathematical content still open is `OverlapPaid`.

## Data (exact tables, #eval in T1/T2/T3.lean, natural derivation `Adv.derOf`; 5,434 sorters, widths 3–8)

- Identity and monotonicity: 0 violations (T3.out).
- All ties: min J by (L0, L1, |L0∩L1|) (L capped at 8), from T3.out:
  (5,5,1)→9; (6,5,2)→7; (7,5,1)→3; (8,5,2)→4; (7,6,1)→2; (7,6,2)→3; (8,6,1)→2;
  (6,7,0)→0; (6,7,1)→1; (7,7,0)→0; (7,7,1)→0; (7,7,2)→1; (7,8,3)→2.
  So: L0 = 5 occurs only with L1 = 5; L1 ≤ 6 always comes with J ≥ |overlap| + 1 (block ≥ 14);
  with L0 ≥ 6, L1 ≥ 7 the overlap exceeds J by at most 1 in the small cases (block ≥ 13).
- Claims I wanted to use that are FALSE on data:
  - "dead gates + live gates with a block-constant input ≥ 12" (natural derivation): one circuit has 11
    (block loss 15; the rest are merges of two live inputs). Over all data the minimum is 11 (T2.out).
  - "level 0 hidden means its five are typed and it has no leak": at loss 5 (care_five) level 0 still
    has a live gate with a dead gate input. A hidden level 1 (loss 5) never has one (f1 = 0).
  - Fixed 10 typed + 2 frontier (already refuted in the repo); superadditivity (overlap is nonzero).
- Hidden level 1 (L1 = 5): block ≥ 14 at the best tie on my run (key [7,5,·]); both hidden: 18.

## What failed
No proof that a coincidence is paid for. `cross_gate` + `reader_of_dead_joint` show a cross gate's
readers are joint losses only if they survive both single ties; a family may contain cross gates
with no surviving reader, so the count needs an argument that the sorter outputs force such readers.

## Smallest open statement
Plain words: at some tie vector of the top two levels, the number of gates lost under both single
ties is at most (gates lost only jointly) + (single-tie losses) − 12.
Lean: `SortVsCheck.OverlapPaid` in Contra.lean (equivalent to `TopBlock2`); with `TopFive01`
assumed, `SortVsCheck.CoincidencePaid`.
Suggested split, consistent with the data above: (a) L1 ≤ 6 or L0 = 5 ⇒ J ≥ overlap + 2 − slack
(hidden case; HiddenTopMaskColl supplies members of J or of L0); (b) L0 ≥ 6 and L1 ≥ 7 ⇒
overlap ≤ J + 1.
