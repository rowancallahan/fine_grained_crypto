# Adversarial test of the top-block split (typed ≥ 10, frontier ≥ 2)

Branch `lead/adversary`. Target statements: `SortVsCheck/TopBlock.lean` — `TopBlock2` (top block of two levels loses ≥ 12 for some tie vector), `TopBlockSplit` (typed lost + frontier ≥ 12 in every derivation), `TypedTenTwoFrontier` (typed ≥ 10 and frontier ≥ 2).

## Result in one paragraph

**`TopBlockSplit` and `TypedTenTwoFrontier` are false, and this is proved in Lean** (`SortVsCheck/TopBlockSplitRefute.lean`, `not_topBlockSplit`, `not_typedTenTwoFrontier`; axioms `propext, Classical.choice, Quot.sound`). The witness is a 17-gate width-3 sorter already in the pool (`w3_17.json` circuit 73, `advC`): at every tie vector it has 8 typed lost gates and 2 frontier gates, while it loses 13 classes. The three missing gates are dead, lost, and neither typed nor frontier: they are computed from dead gates only (for example `a0 ⊕ b0` built from the two level-0 outputs). **`TopBlock2` is not refuted**: the smallest top-block loss seen anywhere is 13. No split of 12 into fixed parts survives. Separately, only typed ≥ 8 and untyped ≥ 2 hold on the data (sum 10); 12 is reached only jointly, as total loss = typed + (dead untyped + frontier + other untyped) ≥ 13. Splitting by tie vector does not help: the counterexamples have the same counts at all four vectors.

## What was measured

Per circuit and per tie vector `(c0, c1)` on levels 0, 1 (all rows, exact), on the circuit's class list in gate order with the gates' own inputs (the "natural derivation"; this is the derivation `der_of_red` gives for a reduced circuit):

- `loss`: lost classes (trivial on the cube, or equal up to complement to an earlier class there).
- `typed`: lost and (block output, or block swap `output ⊕ literal` with both levels in {0, 1}, or reads a block literal). Mirrors `BlkTyped` / `typedLost`.
- `frontier`: not dead, with a dead class as input. Mirrors `frontierB`.
- `dead untyped`: dead (constant on the cube) and not typed. `other`: lost, not dead, not typed, no dead input.
- `typedMin`, `frontierMin`, `sumMin`: the same counts minimised, per class, over every input pair (earlier classes or literals) of which the class is a function. Each such choice is another derivation of the same family in the same order, and `TopBlockSplit` quantifies over all derivations.

Code: `SortVsCheck/Adversary.lean` (`Adv.stats`), exe `adversary` (`AdversaryMain.lean`).

## Commands run

```
export PATH=$HOME/.elan/bin:$PATH
lake build adversary
.lake/build/bin/adversary data/astra/*.json data/core/twokey6/circuits/*.json \
  data/core/twokey6/circuits/long/long_[345].json data/core/twokey6/circuits/masked/*.json \
  data/core/twokey6/circuits/repo2/*_[345].json data/core/twokey6/grow/found/*.json \
  data/longkeys/inflate/*.json data/longkeys/masked/m[345]_*.json > data/core/adversary/corpus.out
# DIAG=1 in front prints one line per circuit (not stored: 5389 lines)
bash data/core/adversary/runmut.sh       # 24 mutation walks, logs in data/core/adversary/mut/
lake build                               # Build completed successfully (5967 jobs).
```

The exe also runs `stdCirc` and `chainCirc` for m = 3, 4, 5, and skips files of width < 3 or > 5. `deep5_w4_an.json` is `deepFive4`; `four_mask.json` is `astraFourMask`. Total: **5389 circuits** (4947 of width 3, 410 of width 4, 32 of width 5). The corpus run takes about 70 s.

Mutation walk (`adversary mut MODE ITERS SEED RMAX FILE IDX`): random share splits (`R = op(x ⊕ y, b) ⊕ …`, half of them masking with a literal) and re-derivations of a gate from another pair of nodes, followed by pruning; accepted when the objective does not increase (rarely when it does). Objective: max over tie vectors of `typedMin` (mode 0), `frontierMin` (mode 1), `sumMin` (mode 2), with loss ≥ 12 required. Starts: `w3_17#73`, `s23plus1_k4#166`, `four_mask`, `w4_grow_e1_k3_s2#0`; 2 seeds each; 30000 steps at width 3, 6000 at width 4.

## Minima

"max" is over the four tie vectors (the tie the claim may choose); "min" is over circuits.

| quantity | width 3 | width 4 | width 5 | after mutation |
|---|---|---|---|---|
| min of max loss | 13 | 13 | 13 | not lowered (loss ≥ 12 was a constraint of the walk) |
| (a) min of max typed | **8** | 9 | 9 | 8 at width 4 (`advTyped8w4`, 30 gates, loss 19) |
| (b) min of max frontier | **1** | 2 | 2 | **0** at width 3 (`advFront0`, 22 gates, loss 15, typed 13) |
| min of max (typed + frontier) | **10** | **11** | **11** | 10 (not lowered) |
| same three, rewired minima | 8 / 1 / 10 | 9 / 2 / 11 | 9 / 2 / 11 | 8 / 0 / 10 |

Counts over the 5389 corpus circuits (natural derivation / rewired minima):

- typed < 10 at every tie vector: 2066 / 2264 circuits (typed = 8: 492 / 536).
- frontier < 2 at every tie vector: 82 / 89 circuits (all width 3).
- no tie vector with typed ≥ 10 and frontier ≥ 2: 2146 / 2350 circuits.
- typed + frontier < 12 at every tie vector: **315 / 386 circuits** (natural: 267 of width 3, 47 of width 4, 1 of width 5), all with loss ≥ 13.

Named designs (natural derivation, per tie vector): `stdCirc` 3–5: typed 9, frontier 4, loss 13–14. `chainCirc` 3–5 and `astraFourMask`: typed 9, frontier 3–5, loss 16–17. `deepFive4`: typed 9, frontier 6, loss 17. `astra_interior`: typed 8, frontier 10–13, loss 31. So (a) already fails on the standard design.

Overlaps asked about: 253 circuits have a class that reads a level-0 and a level-1 literal at once (all chain designs do: one). Outputs that are also readers are the rule, not the exception: in `advC` all four block outputs read a block literal (`a0∨b0`, `a0∧b0`, `a1 ⊕ s`, `b1 ⊕ s`), which is why typed is 8 = 4 outputs + 3 other readers + 1 swap.

## Table: how the loss is made up (tie vector of largest loss, natural derivation)

Circuits with loss ≤ 17 (4875 circuits; the other 514 have loss ≥ 18):

| typed | untyped (= loss − typed) | circuits |
|---|---|---|
| 8 | 5 | 279 |
| 8 | 6 | 113 |
| 8 | 7 | 80 |
| 8 | 8 | 19 |
| 9 | 4 | 791 |
| 9 | 5 | 437 |
| 9 | 6 | 256 |
| 9 | 7 | 68 |
| 9 | 8 | 10 |
| 10 | 3 | 809 |
| 10 | 4 | 554 |
| 10 | 5 | 360 |
| 10 | 6 | 111 |
| 10 | 7 | 15 |
| 11 | 2 | 179 |
| 11 | 3 | 260 |
| 11 | 4 | 231 |
| 11 | 5 | 107 |
| 11 | 6 | 9 |
| 12 | 2 | 35 |
| 12 | 3 | 76 |
| 12 | 4 | 38 |
| 12 | 5 | 3 |
| 13 | 2 | 13 |
| 13 | 3 | 18 |
| 14 | 2 | 3 |
| 14 | 3 | 1 |

Every row has typed + untyped ≥ 13. The minimum loss 13 is made up as 8 + 5, 9 + 4, 10 + 3 or 11 + 2.

Circuits with loss exactly 13, untyped part split (width, typed, frontier, dead untyped, other → circuits):

| width | typed | frontier | dead untyped | other | circuits |
|---|---|---|---|---|---|
| 3 | 8 | 2 | 3 | 0 | 34 |
| 3 | 8 | 3 | 2 | 0 | 117 |
| 3 | 8 | 3 | 1 | 1 | 23 |
| 3 | 8 | 4 | 1 | 0 | 91 |
| 3 | 8 | 4 | 0 | 1 | 14 |
| 3 | 9 | 2 | 2 | 0 | 95 |
| 3 | 9 | 2 | 1 | 1 | 4 |
| 3 | 9 | 3 | 1 | 0 | 406 |
| 3 | 9 | 3 | 0 | 1 | 37 |
| 3 | 9 | 4 | 0 | 0 | 192 |
| 3 | 10 | 1 | 1 | 1 | 17 |
| 3 | 10 | 2 | 1 | 0 | 202 |
| 3 | 10 | 2 | 0 | 1 | 19 |
| 3 | 10 | 3 | 0 | 0 | 565 |
| 3 | 11 | 1 | 0 | 1 | 30 |
| 3 | 11 | 2 | 0 | 0 | 149 |
| 4 | 9 | 2 | 2 | 0 | 25 |
| 4 | 9 | 3 | 1 | 0 | 4 |
| 4 | 9 | 4 | 0 | 0 | 27 |
| 4 | 10 | 2 | 1 | 0 | 6 |
| 5 | 9 | 2 | 2 | 0 | 1 |

Adding the dead untyped gates repairs most cases but not all: max over tie vectors of typed + frontier + dead untyped is ≥ 13 on every circuit of width 4 and 5, and at width 3 it is 12 on 105 circuits and 11 on one (`w3_19.json#473`: loss 15 = typed 10 + frontier 1 + other 4). The mutation walks push "other" up further (for example typed 10, frontier 1, dead untyped 1, other 7 at loss 19).

## Counterexample circuits (Lean definitions)

All in `SortVsCheck/TopBlockSplitRefute.lean`. The `adv_cnts_*` theorems are `decide +kernel` evaluations of `Adv.stats` (list over the four tie vectors of `[loss, typed, frontier, typedMin, frontierMin, sumMin]`) together with `isSorter`.

| name (line) | source | width, gates | counts at every tie vector | theorem (line) |
|---|---|---|---|---|
| `advC` (30) | `data/core/twokey6/circuits/w3_17.json` #73 | 3, 17 | loss 13, typed 8, frontier 2 | `adv_cnts_C` (54); **`adv_counts` (180), `not_topBlockSplit` (220)** |
| `advNewUpper4` (34) | `data/core/twokey6/circuits/repo2/newupper_4.json` #0 | 4, 24 | loss 13, typed 9, frontier 2 | `adv_cnts_newUpper4` (58) |
| `advFront1` (38) | `data/core/twokey6/circuits/s23plus1_k4.json` #166 | 3, 18 | loss 14, typed 11, frontier 1 | `adv_cnts_front1` (62) |
| `advFront0` (42) | mutation walk from `advFront1` (`mut/m1_s2_w3s166.out`) | 3, 22 | loss 15, typed 13, frontier 0 | `adv_cnts_front0` (66) |
| `advTyped8w4` (46) | mutation walk from `four_mask.json` (`mut/m0_s1_w4mask.out`) | 4, 30 | loss 19, typed 8, frontier 5–6 | `adv_cnts_typed8w4` (70) |

`advC` in detail (gate index i is node 6 + i; a0 b0 a1 b1 a2 b2 are variables 0…5). Same at all four tie vectors:

- typed (8): 0 `a0∨b0`, 6 `a0∧b0`, 14, 15 (level-1 outputs, each `literal ⊕ gate 12`), 12 (swap class), readers 1 `a1⊕b2`, 2 `a1⊕b1`, 7 `b0⊕g5`;
- frontier (2): 5 and 10 (each `x ⊕ dead gate`);
- dead, lost, untyped, not frontier (3): 4 = `¬g1 ∧ g2`, 8 = `g0 ⊕ g6` (= `a0⊕b0`, built from the two outputs), 9 = `g7 ∧ g8`;
- survivors (4): 3, 11, 13, 16.

## What Lean verified and what it did not

Verified by the Lean kernel (no `sorry`, no new axiom, no `native_decide`):

- `adv_counts`: for the derivation `der_of_red` of `advC` and every `(c0, c1)`, `typedLost.card ≤ 8` and `frontierB.card ≤ 2`, in the exact sense of `TopBlock.lean`.
- `not_topBlockSplit : ¬ TopBlockSplit` and `not_typedTenTwoFrontier : ¬ TypedTenTwoFrontier`.
- The five `adv_cnts_*` statements: values of the computable counts on the five circuits, and that each is a sorter (`isSorter`).

Not verified in Lean:

- The link between `Adv.stats` and `typedLost` / `frontierB` in general. It is proved only for `advC` (through `adv_counts`). So frontier = 0 on `advFront0`, the width-4 and width-5 failures of the sum, and all corpus statistics are table computations by the exe.
- That `advC` loses exactly 13 (only the table count says so; the refutation does not need it).
- Any lower bound. Typed ≥ 8, untyped ≥ 2 and loss ≥ 13 are observations on 5389 circuits plus 24 short walks, not theorems. The walks only use share splits and re-derivations; typed 7 was not found and not excluded.

Note for the split's owners: the formal counterexample is at `w = 0` (width 3, residual width 1). Restricting `TopBlockSplit` to `w ≥ 1` would not save it on the data: `advNewUpper4` (width 4) and `newupper_5.json` (width 5) have typed 9 + frontier 2 = 11 at every tie vector with loss 13; these two are computed, not proved.

## Which split the data supports

- "typed ≥ 10": false (8). "frontier ≥ 2": false (1 in the pool, 0 after mutation). "typed + frontier ≥ 12": false (10; proved).
- What holds on everything tested: typed ≥ 8; untyped lost ≥ 2; total ≥ 13.
- The untyped part cannot be restricted to frontier gates. It needs at least the dead untyped gates (dead gates fed only by dead gates), and at width 3 also the lost gates that are not dead and have no dead input.
- A statement the data would support: for some tie vector, `typed + #(lost and not typed) ≥ 12`, which is `TopBlock2` itself; or a trade-off form "each typed gate short of 12 is paid for by an untyped lost gate", with typed ≥ 8 as the floor.
