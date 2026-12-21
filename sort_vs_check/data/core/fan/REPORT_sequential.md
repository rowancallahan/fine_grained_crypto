# Sequential view of the top block tie (directory: fan/sequential)

## Idea
`blk w c0 c1` is two successive single ties, in either order (level 0 then the new top level, or
level 1 then the top level of the residual). So block loss = loss1 + loss2 exactly, and each
intermediate family is again a two-key sorter family. No typed/frontier split is used.

## Lean (Seq.lean, compiles with `lake env lean`, axioms [propext, Classical.choice, Quot.sound])
- `top_loss_four_c`: top tie at either value loses >= 4 (from `top_loss_ge_four` + dual).
- `blk_comm`, `blk_image'`: `blk w c0 c1 = embIns (w+2) c1 1 ∘ embIns (w+1) c0 0` (level-1-first order).
- `blk_second_four`, `blk_second_four'`: the second tie loses >= 4 in either order, either value.
- `blk_loss_eight`: UNCONDITIONAL, every tie vector: `N (S.image (precomp (blk w c0 c1))) + 8 ≤ N S`.
- `blk_loss_nine`: `NonTopFive →` for every c0 some c1 loses >= 9 (NonTopFive is a hypothesis).
- `TopSeq K` / `MidSeq K` (Props): if the top tie at c0 (resp. level-1 tie at c1) loses EXACTLY K,
  some value of the other level brings the block loss to 12.
- `topSeq_of_ge`, `midSeq_of_ge`: proved for every K >= 8.
- `topBlock2_of_topSeq : TopSeq 4 → TopSeq 5 → TopSeq 6 → TopSeq 7 → TopBlock2` (no other hypothesis).
- `topBlock2_of_midSeq : NonTopFive → MidSeq 5 → MidSeq 6 → MidSeq 7 → TopBlock2`.
Nothing else is proved. TopBlock2 itself is NOT proved.

## Data (SeqMain.lean, exact on all 2^(2w) rows; output seq_out.txt)
5435 circuits of width >= 3 (4946 w3, 410 w4 incl. deepFive4, 31 w5, 11 w6, 10 w7, 27 w8; JSON files whose `circuits` field has another shape were skipped; sorter check run for w <= 6), all four (c0,c1),
family class counts (non-reduced circuits included).
- Every circuit, EVERY tie vector: loss1 + loss2 >= 13 (min 13 at w = 3..6, 14 at w = 7, 8).
- (5,5), (5,6), (6,5), (6,6) never occur in either order.

Level 0 first (loss1 = top tie of S, loss2 = top tie of the residual), min loss2 given loss1, all c:
| loss1 | 5 | 6 | 7 | 8 | 9 | >=10 |
| min loss2 | 13 (w3 only, 6 circuits, five_22-type) | 7 | 6 | 6 | 6 | 6 |
loss1 = 4 never occurs; loss2 >= 6 always.

Level 1 first (loss1 = level-1 tie of S, loss2 = top tie of the residual), min loss2 given loss1, all c:
| loss1 | 5 (hidden) | 6 | 7 | 8 | 9 | 10 |
| min loss2 | 9 (w3; 10 at w>=4) | 8 | 6 | 6 | 6 | 6 |
Needed for 12: 7 / 6 / 5 / 4. So every case has margin >= 1 on data.
Per circuit, best level-1 single loss is 5 (hidden) or >= 7; best top single loss is 5 (6 circuits, w3) or >= 6.
Note: nt5_18 (w3, 18 gates) has level 1 hidden (5) at both values and block loss only 14 (level-1 tie 5, then top of residual 9),
so "hidden level 1 ⇒ block >= 18" holds only when BOTH levels are hidden.

## What is false / why no cleaner single-tie atom
"The second tie loses >= 6" holds on all data but cannot be a theorem: any sorter family T is a top-tie
residual of a wider sorter (keep T's gates, add a mux layer), and five_22n has top loss 5 at both values.
Only the trade-off (exact loss K of the first tie ⇒ second tie >= 12 − K) can be true. That is exactly
TopSeq K / MidSeq K, and only K ∈ {4,5,6,7} (resp. {5,6,7}) are open.

## Smallest open statements
Plain words (level-1-first, matches the hidden / not-hidden split):
- MidSeq 5 (hidden): level-1 tie loses exactly 5 ⇒ some top tie of the residual loses >= 7 (data: >= 9).
- MidSeq 6: exactly 6 ⇒ >= 6 (data >= 8).  MidSeq 7: exactly 7 ⇒ >= 5 (data >= 6).
MidSeq 7 would follow from a "top tie loses >= 5 for some value" theorem applied to the residual
(in the repo this is conditional on `TwoKeyThinMaskedOpen`; not proved, not wired here).
Lean Prop: `SortVsCheck.MidSeq K` in Seq.lean.
