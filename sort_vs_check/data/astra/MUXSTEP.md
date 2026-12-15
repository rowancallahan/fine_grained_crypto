# Three-key width steps from double top-zero restrictions

The latest main ref examined was `f3b8206`. Its `data/cell33/PIN27.md` and channel note describe the residual premises. The general Lean transfer is in `SortVsCheck/AstraMuxStep.lean`.

- `twoTopZeroW_loss` generalizes the width-two reduction. A first top-zero fixing that loses at least three classes permits a distinct second top-zero fixing with a combined loss of at least six. A first top-one fixing is handled by duality in `widthStep_of_muxResidual`.
- `muxResidual_lastTop` proves the unconditional residual lower bound `B+1` and proves `B+2` when the remaining top bit is unmasked at zero. The compact all-zero residual contains a width-`w+1` sorter with lower bound `B`. The remaining top is relevant, so the one-loss and masking-dichotomy lemmas apply.
- `widthStep_three_eight_of_mux` proves `MuxLowerOpen → WidthStep 3 8`. The double-zero residual premise supplies `B+2` in the branch with a first loss of at least three. The proved `l8Theta` handles the branch where every single loss is at most two. The unconditional `B+1` reaches seven in the first branch. The additional class in the masked case remains open.
- `sortFamBound_nine_from_mux` assumes the stronger residual lower bound `B+3` from parameter `wMux`, and a separate nine-loss peel `L9SmallFrom wSmall` when every single loss is at most two. For `A = max wMux wSmall + 1`, these assumptions carry any seed `B` at width `A` to `B+9k` at width `A+k`. The original widths at the first step are `A` and `A+1`.
- `sortFamBound_nine_catchUp` reaches `8W-4` for every `W ≥ A + (8A-4-B)`, with natural number subtraction. The unconditional seven-step seed is `B=7A-1`, giving the threshold `A + (A-3)` in `sortFamBound_nine_catchUp_seven`. Both eventual premises remain open.

The companion integration adds `AstraInversion.lean` for sections on output fibers and `AstraBaseWidth.lean` for the exact base-width margin comparison described in `BASEWIDTH.md`.

`source /workspace/lean-env.sh` followed by `LEAN_NUM_THREADS=1 lake build` completed successfully with 5,637 jobs. The build reported four existing `sorry` warnings in `Statements.lean` and `Open.lean`. A separate `lake env lean` check importing the built root printed only `propext`, `Classical.choice`, and `Quot.sound` for all 18 public theorems in the three integrated modules.
