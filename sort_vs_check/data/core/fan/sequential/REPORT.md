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

# Round 2: easy cases (Seq2.lean, Kinds.lean, W2.lean)

## Lean (Seq2.lean, imports SortVsCheck.BlockSeq; compiled in mainwt; axioms standard)
- `TopFiveAny` (Prop, OPEN): every two-key sorter family of width >= 2 loses >= 5 at the top tie for
  SOME value. Weaker than the repo's `TwoKeyThinMaskedOpen` (which fixes the value false).
- `topFiveAny_of_thinMasked : TwoKeyThinMaskedOpen → TopFiveAny`.
- `midSeq7_of_topFive : TopFiveAny → MidSeq 7`, `topSeq7_of_topFive : TopFiveAny → TopSeq 7`.
- `topBlock2_of_topFive : TopFiveAny → TopSeq 5 → TopSeq 6 → TopBlock2` (K = 4 and K = 7 gone).
- `topBlock2_of_midSeq56 : NonTopFive → TopFiveAny → MidSeq 5 → MidSeq 6 → TopBlock2`.
TopFiveAny itself is not proved (not attempted beyond reading TwoKeyFive.lean: the open case is
|K| = 3 and masked, the same one the repo has been stuck on).
Data for TopFiveAny: min over circuits of the best top loss is 5 at width 2 (103 circuits; 12 have 5 at
both values) and 5 at width 3; >= 6 at widths 4-8. Never 4. So it holds with no margin.

## Kinds of lost classes (Kinds.lean -> kinds_out.txt; reduced circuits, widths 3-6, all tie vectors)
Kinds: out, swap (out ⊕ literal), rd (reads a tied literal), cs (an input constant on the cube),
eq (inputs equal on cube), triv, nl (non-local merge). Priority in that order.
| first tie | # ties | first-tie kinds | second loss | second-tie kinds at the minimum |
| top, K=5 | 24 | always out2 rd2 cs1 | >= 13 | out2 swap1 rd1 + >= 9 of cs/eq |
| top, K=6 | 10830 | out2 + 4 of rd/cs/swap/eq, never nl or triv | 7:7052, 8:2386, 9+ | out2 swap1 rd2 cs2 or out2 swap1 rd3 cs1 |
| top, K=7 | 5020 | out2 + 5, often one nl | 6:1152, 7:2782, 8+ | out2 rd2 cs2 |
| lvl 1, K=5 | 84 | always out2 swap1 rd2 (the S4 five) | >= 9 | out2 rd3 cs4; cs >= 4 always |
| lvl 1, K=6 | 10 | always out2 swap1 rd2 cs1 | >= 8 | cs = 4 always |
| lvl 1, K=7 | 13218 | S4 five + 2 of cs/rd | 6:8204, 7:2808, 8+ | out2 + 4 of rd/cs/swap/eq |
Claims that hold on every row: second tie always has out >= 1 (2 except when an output class merged
earlier) and out+swap+rd >= 3; when level 1 loses <= 6 first, the top tie of the residual has >= 4
constant-successor losses. No exact-K characterisation is proved in Lean.

## Which atom is hardest
- K = 7: reduced to TopFiveAny (done above).
- K = 5 (hidden): rigid first tie (S4 five / out2 rd2 cs1) and big margin (9 or 13 vs 7 needed), but
  needs the mask theorem (HiddenTopMaskDep/Coll type) and NonTopFive-style exact-five structure.
- K = 6, top-first (`TopSeq 6`): hardest. It is the generic case (10830 of ~16000 ties, all optimal
  circuits), margin exactly 1 (needs 6, data min 7), first tie has no rigid shape (8+ signatures),
  and it says "after a 6-loss top tie the residual's top tie loses >= 6", i.e. a top-six statement
  for a non-minimal family. `MidSeq 6` is rare on data (10 ties, never the best value) with margin 2.

# Round 3 (Seq3.lean, Kinds2.lean -> kinds2_out.txt)

## Lean (Seq3.lean, imports SortVsCheck.BlockSeq2 + TwoKeyAdaptive; compiled in mainwt; axioms standard)
- `embc_eq_embIns`, `topFiveAny_of_adaptive : TwoKeyAM0OpenAdaptive → TopFiveAny`.
- `MidSeqMax K`: `MidSeq K` with the extra hypothesis that the other level-1 value loses at most K.
- `midSeqMax_of_midSeq : MidSeq K → MidSeqMax K`.
- `topBlock2_of_midSeqMax : NonTopFive → TopFiveAny → MidSeqMax 5 → MidSeqMax 6 → TopBlock2`
  (c1 := the better level-1 value).
Not proved: MidSeq 6, MidSeqMax 6, TopFiveAny, TwoKeyAM0OpenAdaptive.

## (A) level-1 loss exactly 6
- 5 reduced circuits (10 ties with c0), widths 3 and 4. Shape always out2 swap1 rd2 cs1; residual top tie
  loses 8-10 with >= 4 constant successors. Details per circuit in kinds2_out.txt (MID6 lines).
- In all 5 the OTHER level-1 value loses 7 or 8. Over all 5,435 circuits the best level-1 loss is 5 or
  >= 7, never 6. So `MidSeqMax 6` has no instance on the corpus, and the live route no longer needs
  `MidSeq 6` itself.
- `MidSeqMax 6` is not vacuous in general (pad a hidden-level circuit with one gate lost at both values),
  so it still needs a proof; no proof found. With TopFiveAny it is one class short (6 + 5 = 11).

## (B) TopFiveAny: what exactly remains
- Weakest repo hypothesis: `TwoKeyAM0OpenAdaptive` (TwoKeyAdaptive.lean). Its case: first non-symmetric
  gate g with |KSet| = 3, masked at t', and at BOTH constants at most 4 contraction-type deaths
  (`TopKillsCc c`: gate with an input constant on the tie, or inputs equal up to complement, plus AND, OR).
  Then the fifth loss must be a non-local merge.
- Corpus test (Kinds2.lean, widths 2-6, 5,6xx circuits): every circuit has >= 5 contraction-type deaths
  at some constant (min over circuits of max_c = 5 at widths 2 and 3, 6 at widths 4-6). So the open case
  has NO instance on the corpus; on data TopFiveAny always follows from the proved `step5_of_contr5c`.
- Width-2 split: not done. Width 2 is not a finite kernel check as stated (families are arbitrary SL
  subsets of BF 4; no size bound), and the repo's width-2 results bound N from below only.
