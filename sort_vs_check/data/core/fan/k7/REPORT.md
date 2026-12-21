# k7: `MidSeq 7` is false, and so is `TopBlock2` itself

## Result (Lean-accepted, kernel-checked)
File `BlockTen.lean` (compiles in mainwt with `lake env lean`, about 7 s; no `sorry`, no `axiom`,
no `native_decide`; every theorem below prints `[propext, Classical.choice, Quot.sound]`).

- `SortVsCheck.CircTest.not_topBlock2 : ¬ TopBlock2`
- `not_midSeq7 : ¬ MidSeq 7`, `not_midSeqMax7 : ¬ MidSeqMax 7`
- `not_midSeq6 : ¬ MidSeq 6`, `not_midSeqMax6 : ¬ MidSeqMax 6`
- `not_topSeq4 : ¬ TopSeq 4`
- `b10_numbers`: exact numbers for the counterexample (below).

Counterexample `blockTen4`: 36 gates, width 4, a two-key sorter, all 36 gates distinct classes.
At BOTH values: top tie loses exactly 4, level-1 tie exactly 6, level 2 loses 9, level 3 loses 15.
Every one of the four top block ties (c0, c1) keeps 26 of 36 classes, i.e. loses exactly 10 < 12.
`blockTen4p` = `blockTen4` plus one gate `a1 XOR a2`: level-1 tie loses exactly 7 (both values),
the top tie of the residual loses exactly 4 (both values), block ties lose 11.
The repo's own `isSorter` / `exactLoss` / `classesOn` give the same numbers (`Eval.lean`, `#eval`).

New bridges proved in the same file (generic in the width):
- `length_le_N_blk`: class count of a block-tie residual from tables (block analogue of `length_le_N_resC`).
- `lost_ge`, `triv_res`: gates whose table is constant / a surviving literal on the tie cube are lost
  gates of the derivation; with `der_exact_loss` this gives EXACT single-tie losses (`tie_exact`,
  `top_exact`, `mid_exact`).
- `midSeq_refute`, `midSeqMax_refute`, `topSeq_refute`, `topBlock2_refute`: one Boolean table check
  (`chkTie`, `chkBlk`) on any reduced width-(w+3) circuit refutes the corresponding atom.

## How the circuit works (hand construction, `build.py: design1`)
Inputs a_j = 2j, b_j = 2j+1, level 0 = top. Masks are literals of the LAST level, so no tie of
levels 0 or 1 kills a mask.
- Level 2 (base): p2 = a2^a3, d2 = a2^b2; X2 = p2 & d2 is "a3 XOR (key a > key b on levels 2,3)", never a gate.
- Level 1: readers p1 = a1^a3, q1 = b1^a3 only (plus d1 for the outputs).
  G1 = MAJ(p1, NOT q1, X2), computed topFour3-style from the shares (6 AND-type gates + OR).
  Tie level 1: p1, q1 become literals; nothing else merges.
- Re-mask: E1 = d3 | G1, E2 = NAND(d3, G1); E1 & E2 = G1 ^ d3 = "b3 XOR lower comparison".
- Level 0: readers t = a0^b3, u = b0^b3 only (plus AND, OR outputs).
  G = MAJ(t, NOT u, E1 & E2), again distributed over the two shares; swap signal gt = G ^ b3.
- Outputs: s_j = d_j & gt, min_j = a_j ^ s_j, max_j = b_j ^ s_j (j = 1, 2, 3).
Lost at the level-1 tie: d1, p1, q1, s1, min1, max1 (6). Lost at the top tie (of S or of the
residual): AND, OR, t, u (4). The two masks (a3 for level 1, b3 for level 0) must differ: with the
same mask the top share gates collapse at the double tie (the first attempt failed this way).

## What this means for the plan
- The trade-off "one cheap tie forces the adjacent tie to be expensive" is false for the pair
  (level 0, level 1) when the masks come from a third level. The cost moves to the mask level
  (level 3 loses 15 here), not to the adjacent level.
- `topBlock2_of_midSeq`, `topBlock2_of_topSeq`, `topBlock3_of_topSeq3` now have a false conclusion
  or hypothesis; `TopBlock3` is not refuted in Lean here (not attempted; the same nesting should
  give 4 + 6 + 6 = 16 < 18 at width 5, unchecked).
- The counterexample is BIG (36 > 6*4 - 5 = 19). `blockSix2_of_topBlock2` discards the size
  hypothesis `N S + 5 ≤ 6 * (m + 2)` of `BlockSix 2`; that hypothesis must be kept.

## Size-restricted replacements (`Small.lean`, Lean-accepted, standard axioms)
- `TwoLB m`: every width-m two-key family has `6 * m ≤ N S + 4` (the induction hypothesis).
- `TopBlock2SmallAt w`: `TopBlock2` at width w+3 only for `N S + 5 ≤ 6 * (w + 3)`. OPEN.
- `blockSix2_of_topBlock2Small : (∀ w, TopBlock2SmallAt w) → BlockSix 2`.
- `MidSeqSmallAt w K`: `MidSeq K` at width w+3 for small families.
- `small_tie_le_five : TwoLB (w+2) → small S → every single tie (any level, any value) loses ≤ 5`.
- `midSeqSmallAt_of_ge_six : TwoLB (w+2) → 6 ≤ K → MidSeqSmallAt w K` (so K = 6, 7 are vacuous
  once the size hypothesis and the bound one level down are used; this is the proved replacement
  for the target `MidSeq 7`).
- `topBlock2SmallAt_of_midFive : NonTopFive → TwoLB (w+2) → MidSeqSmallAt w 5 → TopBlock2SmallAt w`.
- `twoLB_of_topBlock2SmallAt : TwoLB (w+1) → TopBlock2SmallAt w → TwoLB (w+3)` and
  `topBlock2SmallAt_of_twoLB : TwoLB (w+3) → TopBlock2SmallAt w`: given the bound two levels down,
  `TopBlock2SmallAt w` is exactly the induction step, no weaker.

## Smallest remaining open statement
Plain words: a two-key sorter family of width w+3 with at most 6(w+3) - 5 classes, in which the
level-1 tie at c1 loses exactly 5, has a value c0 whose top block tie loses at least 12
(equivalently the top tie of the level-1 residual loses at least 7). `NonTopFive` is still a hypothesis.
Lean Prop: `SortVsCheck.MidSeqSmallAt w 5` (Small.lean), to be proved assuming `TwoLB (w + 2)` and
`TwoLB (w + 1)`. Under those hypotheses the family is extremely rigid: every single tie loses
at most 5 and every top block tie at most 11, so the statement is a contradiction proof
("no such small family exists"), not a counting inequality that holds for all families.

## Not done / not claimed
- No proof of `MidSeqSmallAt w 5`, `TopBlock2SmallAt w`, `NonTopFive`.
- `TopBlock3`, `TopSeq 5/6/7`, `MidSeq 5`, `TopSeq3 K` not refuted here. `TopSeq 5` would follow
  from `blockTen4` plus one padding gate dying at the top tie (4+1, block 11); not checked in Lean.
- Step (1) of the brief (a Lean characterisation of "top loss exactly 4 at both values") was not
  written; the construction made it unnecessary.

## Files
- `BlockTen.lean` – bridges, both circuits, all refutations.
- `Small.lean` – size-restricted Props and reductions.
- `Eval.lean` – `#eval` cross-check with the repo's `exactLoss` / `classesOn`.
- `build.py`, `ev.py`, `mk3.py` – my own construction / table generator (not repo Python);
  `BlkBridge.lean`, `Exact.part`, `Gen.part` – sources that `mk3.py` concatenates into `BlockTen.lean`.
