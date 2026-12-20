module

public import SortVsCheck.SeedFree
public import SortVsCheck.TwoKeyBase8

/-!
# Seed 14 at width 3: what is proved, and the named remainders

Target `SortFamBound 2 3 14`. Proved so far: `SortFamBound 2 3 12`
(`sortFamBound_two_4w`: `sort22_N8` plus four classes for the top step).

Two named open premises, each a plain `Prop`, with conditional theorems:

* `Width2Nine : TwoKeyN 2 9`. Two 2-bit keys need nine classes. With the proved four-class step
  this gives `SortFamBound 2 m (4 * m + 1)` for `m ≥ 2` (`sortFamBound_two_4w_succ_of_nine`), in
  particular `SortFamBound 2 3 13`.
* `TopKillAt3 k`: the top tie at width 3 (fix both top bits to `0`, or to `1` through the dual)
  removes at least `k` classes. Then `TwoKeyN 2 B → TwoKeyN 3 (B + k)`.
  `Seed14Remainder` is the disjunction of the two ways to reach 14: `k = 6` from the proved base 8,
  or `k = 5` from `Width2Nine`.

Evidence for the open premises is numerical only (not certified here): an exhaustive search over
class-set states (`data/twokey22/bfs.cpp`) finds no 8-class family containing the 2-bit sorter
outputs, and every enumerated 9-gate 2-bit circuit and the 17-gate 3-bit circuit have top-tie
kills of 6 and 7 respectively (`data/twokey22/seed14_check.py`).
-/

@[expose] public section

namespace SortVsCheck

open Cslib.Circuits
open scoped Classical

/-- **Open (named).** Two 2-bit keys: every straight-line family containing the four sorter
outputs has at least nine non-trivial classes. -/
def Width2Nine : Prop := TwoKeyN 2 9

/-- **Open (named).** The top tie at width 3 removes at least `k` classes (for the family or for
its dual). -/
def TopKillAt3 (k : ℕ) : Prop :=
  ∀ S : Finset (BF (2 * (1 + 2))), SL S →
    (∀ p, IsWire S (fun z => sort2 (1 + 2) z p)) →
    N (S.image (precomp (emb0 (1 + 1)))) + k ≤ N S ∨
      N ((S.image dual).image (precomp (emb0 (1 + 1)))) + k ≤ N S

/-- The two routes to seed 14: kill 6 from the proved base 8, or kill 5 from `Width2Nine`. -/
def Seed14Remainder : Prop := TopKillAt3 6 ∨ (Width2Nine ∧ TopKillAt3 5)

/-- A top-tie kill of `k` at width 3 lifts a width-2 bound `B` to `B + k`. -/
theorem twoKeyN_three_of_kill {k B : ℕ} (H : TopKillAt3 k) (h : TwoKeyN 2 B) :
    TwoKeyN 3 (B + k) := by
  intro S hS hW
  rcases H S hS hW with h0 | h1
  · have := h _ (sl_cmp _ (emb0_atom (1 + 1)) hS) (sort2_emb0_wires hW)
    omega
  · have := h _ (sl_cmp _ (emb0_atom (1 + 1)) (sl_dual hS))
      (sort2_emb0_wires (sort2_dual_wires hW))
    omega

/-- **`Seed14Remainder` gives the seed 14.** -/
theorem seed14_of_remainder (H : Seed14Remainder) : SortFamBound 2 3 14 := by
  refine twoKeyN_iff.2 ?_
  rcases H with h6 | ⟨h9, h5⟩
  · exact twoKeyN_three_of_kill h6 sort22_N8
  · exact twoKeyN_three_of_kill h5 h9

/-- `TopKillAt3 5` alone gives `13`. -/
theorem sortFamBound_two_three_13_of_kill5 (H : TopKillAt3 5) : SortFamBound 2 3 13 :=
  twoKeyN_iff.2 (twoKeyN_three_of_kill H sort22_N8)

/-- `TopKillAt3 6` gives `14` from the proved base. -/
theorem sortFamBound_two_three_14_of_kill6 (H : TopKillAt3 6) : SortFamBound 2 3 14 :=
  twoKeyN_iff.2 (twoKeyN_three_of_kill H sort22_N8)

/-- **`Width2Nine` gives `4 * w + 1` classes for two `w`-bit keys, `w ≥ 2`.** -/
theorem sortFamBound_two_4w_succ_of_nine (h : Width2Nine) {w : ℕ} (hw : 2 ≤ w) :
    SortFamBound 2 w (4 * w + 1) := by
  have := two_key_N_of_base (w₀ := 2) (B := 9) (by omega) h hw
  rw [show 9 + 4 * (w - 2) = 4 * w + 1 by omega] at this
  exact twoKeyN_iff.2 this

/-- `Width2Nine` gives `SortFamBound 2 3 13`. -/
theorem sortFamBound_two_three_13_of_nine (h : Width2Nine) : SortFamBound 2 3 13 := by
  simpa using sortFamBound_two_4w_succ_of_nine h (w := 3) (by omega)

/-- Gate count: `Width2Nine` gives `4 * w + 1` gates for sorting two `w`-bit keys in `B₂`. -/
theorem two_key_lower_bound_4w_succ_of_nine (h : Width2Nine) {w : ℕ} (hw : 2 ≤ w)
    (C : Circuit (fullSignature 2 Bool) (2 * w) (2 * w)) (hC : Sorts B2 C) :
    4 * w + 1 ≤ C.size := by
  have := two_key_lower_bound_of_base (w₀ := 2) (B := 9) (by omega) h hw C hC
  omega

end SortVsCheck

#print axioms SortVsCheck.seed14_of_remainder
#print axioms SortVsCheck.sortFamBound_two_4w_succ_of_nine
#print axioms SortVsCheck.sortFamBound_two_three_13_of_nine
#print axioms SortVsCheck.sortFamBound_two_three_13_of_kill5
