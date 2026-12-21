# Frontier angle: report

## Outcome
Piece (ii) and the split it belongs to are false, and the falsity is now Lean-proved.
The repo's open Props `TopBlockSplit` and `TypedTenTwoFrontier` (SortVsCheck/TopBlock.lean) are refuted.
`TopBlock2` itself is untouched (the witness loses 13 at every tie vector).

## Lean-verified (no sorry, no axiom, no native_decide; axioms `[propext, Classical.choice, Quot.sound]`)

`Refute.lean`
- `Frontier.not_topBlockSplit : ¬ TopBlockSplit`
- `Frontier.not_typedTenTwoFrontier : ¬ TypedTenTwoFrontier`
- `Frontier.nu_bound`: for the witness and every tie vector, typed lost + frontier ≤ 11 in the circuit's own derivation.
- Witness `nu` = data/core/twokey6/circuits/repo2/newupper_3.json (17 gates, width 3). Nodes 0..5 are a0,b0,a1,b1,a2,b2.
  - Dead on every block cube: 9 gates. Typed: 9 (4 outputs, 4 further readers, 1 swap).
  - g10 = (a1⊕a2) ∧ (a1⊕b1) and g13 = g12 ∧ (a0⊕b0) are dead, untyped, and not frontier (frontier gates are live).
  - Frontier: g11, g14 only. Loss 13 = 9 dead + 2 live readers + 2 frontier.
- Method: `der_of_red` bridge; finite facts by `decide +kernel` on 64-row tables; residual keeps ≥ 4 classes (`four_le_res`), so lost ≤ 13, minus the two dead untyped gates.

`Split.lean` (general, any width, any derivation)
- `Frontier.dead_bdry_le`: N(residual) + #dead + #boundary ≤ N S, where boundary = live gate with an input constant on the cube (dead gate or block literal).
- `Frontier.typed_frontier_sub`: typedLost ∪ frontierB ⊆ dead ∪ boundary (the new split dominates the old one).
- `Frontier.topBlock2_of_deadBoundary : DeadBoundary12 → TopBlock2`.

## Data (exact, all rows; Test.lean, Test2.lean, Test3.lean, run with `lake env lean --run`)
Inputs: data/astra, data/core/twokey6/circuits (+ chain, long, masked, repo2), grow/found, stdCirc/chainCirc 3..6. Widths 3..6.
- max over tie vectors of #frontier is 1 in 82 circuits (all width 3). So "≥ 2 frontier gates" fails.
- Typed lost count is 8 or 9 in most small circuits. So "10 distinct typed" fails.
- max_c (typed + frontier) < 12 in about 300 circuits, minimum 10 (w3_17, w3_19). newupper_3..6 all give 11.
- max_c (dead + boundary) ≥ 12 in every circuit except one: a 19-gate width-3 sorter in w3_19.json with 11 (loss 15).
  So `DeadBoundary12` is also false on data (not Lean-refuted).
- That circuit shows the third loss mechanism: "silent" gates. Both inputs are live and non-constant, but an input has already collapsed to a literal or a duplicate, e.g. g12 = (a2⊕b2) ⊕ g11 with g11 ≡ ±b2 on the cube, so g12 ≡ ±a2.

## What failed and why
- Idea (a), "a dead gate must feed a live one": only one boundary gate is forced by the dependency-path argument (a lower output depends on a0; the first live gate on a dependency path from a0 is a live reader or a frontier gate). It can be a live reader, so zero frontier gates is not excluded by this argument, and the paths from the four literals can share it.
- Idea (b), two gates from max/min rows or from the greater/equal facts: refuted by the 82 circuits with one frontier gate.
- All four tie cubes are "prefix equal" cubes, so deadness on a cube says nothing about the gate off the cube. Any counting argument has to use the full function, not the cube.
- No trade-off statement was proved. I did not find one that is both true on all data and simpler than the loss itself.

## Smallest remaining open statement
Plain words: lost = dead ⊔ boundary ⊔ silent (silent = live, no constant input, still lost). For some tie vector the three together number at least 12. Dead + boundary alone reaches 12 on all but one held circuit; the gap is covered by silent gates, each of which has a lost live gate as an input.

Lean Prop: it is `TopBlock2` unchanged. The partial reduction that is proved is `DeadBoundary12 → TopBlock2`, with `DeadBoundary12` false on one circuit. A candidate that data does not contradict:

```lean
def DeadBoundarySilent12 : Prop :=
  ∀ w S, SL S → (∀ p, IsWire S (fun z => sort2 (w + 3) z p)) →
    ∃ c0 c1 : Bool, ∀ k g op U V, Der S k g op U V →
      12 ≤ (deadSet w k c0 c1 g).card + (bdry w k c0 c1 g U V).card +
        ((Finset.range k).filter fun i => lostGate (blk w c0 c1) g i ∧
          ¬ DeadB w c0 c1 g i ∧ i ∉ bdry w k c0 c1 g U V).card
```
This is equivalent to `TopBlock2` by `der_exact_loss`, so it is a restatement, not a reduction.
