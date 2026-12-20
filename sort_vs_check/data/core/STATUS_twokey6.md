# Two-key slope 6 from the top (target: ∀ m ≥ 4, SortFamBound 2 m (6m − 2))

Verdict: **INCONCLUSIVE, and the constant is one short even if slope 6 holds.**
- Solver data supports "the top tie kills ≥ 6" at width 3.
- No proof.
- Slope 6 plus the proved seeds gives at most 6m − 3, while the premise needs 6m − 2.

Scripts: `data/core/twokey6/` (`tk.py` kills, `walk3.py` SORT(2,3) families, `adv2.py` adversary adapted from `crazy/adv.py`, `jsonk.py`, `an3.py`).
All solver results are uncertified (CaDiCaL via pysat).

## 1. Additive route (top side)

S is a two-key family at width m+1. T = S | a_top := c, with loss ℓ1. U = T | b_top := c, with loss ℓ2.
U contains a width-m two-key sorter, so
**N(m+1) ≥ N(m) + ℓ1 + ℓ2**, and ℓ1 + ℓ2 is exactly the top-tie kill.

- Proved: ℓ1 ≥ 3 and ℓ2 ≥ 1 (`step4_split`), so **k = 4** (`two_key_N_of_base`, `sortFamBound_two_4w`).
- The I/D split does not add anything. Write T = I ⊔ D, with D the classes depending on b_top; `twoKey_dependent_three` gives |D| ≥ 3m.
  - U consists of I and the zero-restrictions of D, so N(T) = N(U) + ℓ2 is all one gets.
  - The 3m dependent classes include the 2m low outputs. Their restrictions are the width-m sorter outputs, which survive in U, so they are not losses.
  - The b_top := 1 side kills ≥ 2m (every output becomes a literal) but leaves no sorter, so it gives no recursion.
- **k = 6 needs ℓ1 + ℓ2 ≥ 6 for the best tie.** The data shows the split is not fixed.
  Best-tie (ℓ1, ℓ2) over 1774 optimal SORT(2,3) families: (5,1) 925, (4,2) 581, (5,2) 158, (4,3) 87, (3,3) 19, (3,4) 4.
  So neither ℓ1 ≥ 4 nor ℓ2 ≥ 2 holds universally, and a proof must count the whole tie (both tops together), not each zero separately.
  Reading it as a gadget: the dying part matches the LSB construction's top block (c, a, b) → (s, min, max), which costs exactly 6 (`experiments/sort2_upper.md`).
  "Kill ≥ 6" is chain additivity for that top block.

## 2. Top-tie route, solver evidence

| set | families | best top-tie kill |
|---|---|---|
| SORT(2,3), 17 gates (optimal-known), local-resynthesis walk from the repo circuit | 1774 | 6: 1525, 7: 249; **never < 6** |
| repo json SORT(2,2) 9, SORT(2,3) 17, SORT(2,4) 24 gates | 1 each | 6, 7, 7 |
| SORT(2,2) adversary: both ties kill ≤ 5 | r = 9, 10: SAT (kill 5 exists); r ≥ 11: impossible by counting | width 2 is degenerate (residual on 2 variables, only 5 classes exist) |
| SORT(2,3) adversary: both ties kill ≤ 5 | r = 17, 18, 19: **no answer** in 1800 s each | open |

The width-2 step really can kill only 5. So the slope-6 claim can only start at width ≥ 3, i.e. for the step from width 3 down to 2 and above.
The walk sample is all 17-gate families. Non-optimal sizes are covered only by the adversary, which did not finish.
The exhaustive 9-gate SORT(2,2) enumeration did not finish in about 50 min and was stopped. It is irrelevant anyway, since width 2 is degenerate.

## 3. The constant

| seed | step | result | premise 6m − 2? |
|---|---|---|---|
| N(2) ≥ 8 (proved, `sort22_N8`) | kill ≥ 6 from width 3 on | 6m − 4 | fails by 2 |
| N(2) ≥ 9 (SAT-exact SORT(2,2) = 9; not in Lean at family level) | kill ≥ 6 from width 3 on | 6m − 3 | fails by 1 |
| N(3) ≥ 16 | kill ≥ 6 from width 4 on | 6m − 2 | **ok** |
| N(4) ≥ 22 | kill ≥ 6 from width 5 on | 6m − 2 | **ok** |

- **Why one short matters.** With L = 6m − 3, `twoTopZeroW_twoKey_add` gives the residual 8m − 3 = B + 1 at B = 8m − 4. That is the tight case again.
  Equivalently, the three-key chain then sustains exactly 8W − 5, which ties the checker; strict separation needs one more class.
- **Where the +1 could come from:**
  - N(3) ≥ 16, i.e. SORT(2,3) ≥ 16 up to complement (SAT at ≤ 15 gates). The repo's direct SAT timed out at 12–16 (`experiments/sort2_upper.md`).
  - Some width with top-tie kill ≥ 7. Not universal at width 3: 1525 of 1774 families have best kill exactly 6.
  - N(4) ≥ 22, or a +1 elsewhere in the three-key chain.

## Where it stops
- The statement to prove is "the top tie of a two-key sorter family at width ≥ 3 kills ≥ 6". This is chain additivity for the 6-gate top block. The proved count is 4.
- Even with it, a seed of N(3) ≥ 16 is required. That needs SAT for SORT(2,3) at 15 gates, which timed out in the repo's run.

---

## Follow-up: formal pieces and the case split (Lean: `TwoKeyTopSix.lean` (renamed on main), `TwoKeyTopPieces.lean`)

Build: `lake build SortVsCheck.TwoKeyTopPieces` → `Build completed successfully (5498 jobs).` Axioms: standard only.

### Statements
- `TwoKeyTopSix` (width w+2 ≥ 4): the tie at 0 (`emb0`) or the tie at 1 (the 0-tie of the dual family) kills ≥ 6.
- `TwoKeySeed16 := SortFamBound 2 3 16`.
- `sortFamBound_two_six : TwoKeyTopSix → TwoKeySeed16 → ∀ m ≥ 3, SortFamBound 2 m (6m − 2)`, composed into
  `strictSeparation_three_of_twoKeyTopSix`. Main turned these into `TheLemma.lean` (`piece_step`, `piece_seed`).

### Piece S split (all proved except the named residuals)
- `tieKill_of_K`: the 0-tie kills ≥ |K| + 1. K = the first non-symmetric gate g plus every class that is a function of the two top bits alone.
  The proof is `lemma_K` (fixing g's top variable kills K) plus `Mask.drop_one` on the other top bit.
- `tieKill_of_K_unmasked`: ≥ |K| + 2 if the family after `t := 0` is not `Mask.Masked` at the other top bit (`masking_dichotomy`).
- Since |K| ≥ 3 (`three_le_card_KSet`): six is **proved** for |K| ≥ 5, and for |K| = 4 unmasked. Five is proved for |K| ≥ 4, and for |K| = 3 unmasked.
- **S1** `TwoKeyTopFive` ⟸ `TwoKeyThinMaskedOpen` (`twoKeyTopFive_of_thinMasked`; existing open Prop: |K| = 3 and masked).
- **S** `TwoKeyTopSix` ⟸ `TwoKeySixResidualOpen` (`twoKeyTopSix_of_residual`). The residual is: |K| = 3 (masked or not), or |K| = 4 and masked.
- **S2** (the sixth, given the fifth) = the gap between these two residuals:
  - |K| = 3 unmasked (5 proved, 6 open);
  - |K| = 4 masked (5 proved, 6 open);
  - |K| = 3 masked (both open).

### Where real circuits sit (1915 optimal 17-gate SORT(2,3) families, first non-symmetric gate in stored order)
| \|K\| | best top-tie kill 6 | kill 7 |
|---|---|---|
| 3 | 723 | 112 |
| 4 | 939 | 141 |
| ≥ 5 | 0 | 0 |

So the proved cases for six (|K| ≥ 5) **never occur** in optimal circuits. Six always comes from more than K.
What dies under the best top tie:
- 2–4 classes that are functions of the two top bits alone;
- 0–3 other classes that become literals or constants;
- 1–5 merges between distinct classes.

Smallest named open Props (in order of difficulty):
1. `TwoKeyThinMaskedOpen` (S1). Notes §6–8: the doubly masked thin top. The fifth kill must be a reader collapse or a merge (H2 in notes §7.1).
2. `TwoKeySixResidualOpen` (S). It includes the |K| = 4 masked and |K| = 3 unmasked cases. In 1423 of the 1915 optimal families (74 %), at least 3 of the top-tie kills are merges of two distinct classes, not deaths
   (`twokey6/why.py`: (kill, top-only, other-trivial, merges) rows).
   **This merge is the first case that resists**: nothing in the K / masking calculus forces two distinct non-top classes to merge.

### Piece seed (N(3) ≥ 16)
- No proved step reaches it. Lean has N(2) ≥ 8 and a 4-step, which gives 12.
- Solver facts:
  - (a) SORT(2,2) up to complement: 8 gates UNSAT (51 s), so N(2) = 9. Not in Lean.
  - (b) In all 1915 optimal SORT(2,3) families, the **middle tie** (a₁ = b₁ = c, either c) kills exactly 7. In 253 of them the top tie also kills 7.
- So "some tie at width 3 kills ≥ 7" plus N(2) ≥ 9 would give 16. That is two finite facts, both currently solver-only.
- The width-2 residual is not degenerate (4 variables), so the 7 is not forced by counting.
- SAT adversary for "every tie at every level kills ≤ 6" at 17 and 18 gates: running at the time of writing (see the next line).

### Update: seed-free target (`TwoKeyTopSixFrom1`, widths w+2 ≥ 3)
- Both pieces are restated for `1 ≤ w`. `TwoKeyTopFive` and `TwoKeySixResidualOpen` now range over w+2 ≥ 3; the proofs did not use w ≥ 2.
- New: `twoKeyTopSixFrom1_of_residual : TwoKeySixResidualOpen → TwoKeyTopSixFrom1` and
  `strictSeparation_three_of_sixResidual` (`TwoKeyTopPiecesFrom1.lean`). Standard axioms.
- Full `lake build` → `Build completed successfully (5841 jobs).` The only sorries in the tree are main's `TheLemma.lean` pieces.
- Data for the new width 3 → 2 case: in the 1915 optimal SORT(2,3) families the best top tie kills ≥ 6, and |K| ∈ {3, 4}. So all of them fall in the residual Prop.
