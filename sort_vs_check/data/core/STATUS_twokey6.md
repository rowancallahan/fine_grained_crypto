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
