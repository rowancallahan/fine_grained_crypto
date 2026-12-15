module

public import SortVsCheck.Nand.Fam
public import SortVsCheck.Nand.TwoKeyNand

/-!
# SIDE STATEMENT (NAND basis): separation reduced to one open key-kill Prop

`NandKeyKill K` (OPEN): for `n ≥ 2`, adding a key to a NAND sorter family adds at least
`5w - K` non-atom functions (`NandFamBound`).  With the proved two-key base
`TwoKey.twoKeyNF_all` (`≥ 5w - 1`), `NandKeyKill 1` gives every NAND sorter on `n ≥ 2` keys
at least `(n-1)(5w-1) = 5nw - n - 5w + 1` gates, which beats the proved checker
`(n-1)(5w-3) + 2(n-2) = 5nw - n - 5w - 1`: `StrictSeparationNand n w` for all `n ≥ 2`, `w ≥ 1`.
-/

@[expose] public section

namespace SortVsCheck.Nand
open Cslib.Circuits SortVsCheck

theorem nsl_twoKey {m : ℕ} {S : Finset (BF m)} (h : NSL S) : TwoKey.NSL S := by
  induction h with
  | empty => exact TwoKey.NSL.empty
  | step u v _ hu hv ih => exact TwoKey.NSL.step u v ih hu hv

/-- PROVED base in `NandFamBound` form: two keys need `5w - 1` non-atom functions. -/
theorem nandFamBound_two {w : ℕ} (hw : 1 ≤ w) : NandFamBound 2 w (5 * w - 1) := by
  intro S F hF hS hW
  obtain rfl := hF.eq_sort2
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  have := TwoKey.twoKeyNF_all v S (nsl_twoKey hS) hW
  have e : 5 * (v + 1) - 1 = 5 * v + 4 := by omega
  rw [e]
  exact this

/-- **OPEN.** Removing a key costs at least `5w - K` non-atom functions, for `n ≥ 2` remaining
keys and widths `w ≥ w0`. The target instance is `K = 1`. -/
def NandKeyKill (K w0 : ℕ) : Prop :=
  ∀ n w B : ℕ, 2 ≤ n → w0 ≤ w → NandFamBound n w B → NandFamBound (n + 1) w (B + (5 * w - K))

theorem nandFamBound_of_keyKill {K w0 : ℕ} (h : NandKeyKill K w0) {w : ℕ} (hw : 1 ≤ w)
    (hw0 : w0 ≤ w) : ∀ k : ℕ, NandFamBound (2 + k) w (5 * w - 1 + k * (5 * w - K)) := by
  intro k
  induction k with
  | zero => simpa using nandFamBound_two hw
  | succ k ih =>
    have := h (2 + k) w _ (by omega) hw0 ih
    rw [show 2 + (k + 1) = 2 + k + 1 by omega,
      show 5 * w - 1 + (k + 1) * (5 * w - K) = 5 * w - 1 + k * (5 * w - K) + (5 * w - K) by ring]
    exact this

/-- **CONDITIONAL** (open: `NandKeyKill 1 w0`). Every NAND sorter on `n ≥ 2` keys of `w ≥ max 1 w0`
bits has at least `5nw - n - 5w + 1` gates. -/
theorem nand_sorter_of_keyKill {w0 n w : ℕ} (h : NandKeyKill 1 w0) (hn : 2 ≤ n) (hw : 1 ≤ w)
    (hw0 : w0 ≤ w) (C : Circuit nandSig (n * w) (n * w)) (hC : Sorts nandI C) :
    5 * n * w + 1 ≤ C.size + n + 5 * w := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 + k := ⟨n - 2, by omega⟩
  have hb := size_of_nandFamBound (nandFamBound_of_keyKill h hw hw0 k) C hC
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  rw [show 5 * (v + 1) - 1 = 5 * v + 4 by omega] at hb
  nlinarith

/-- **CONDITIONAL** (open: `NandKeyKill 1 w0`). NAND strict separation for all `n ≥ 2`,
`w ≥ max 1 w0`. -/
theorem strictSeparationNand_of_keyKill {w0 n w : ℕ} (h : NandKeyKill 1 w0) (hn : 2 ≤ n)
    (hw : 1 ≤ w) (hw0 : w0 ≤ w) : StrictSeparationNand n w := by
  obtain ⟨K, hK, hs⟩ := exists_checker_nand (n := n) (w := w) hn hw
  refine ⟨K, hK, fun S hS => ?_⟩
  have hb := nand_sorter_of_keyKill h hn hw hw0 S hS
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 + k := ⟨n - 2, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  rw [show 2 + k - 1 = k + 1 by omega, show 2 + k - 2 = k by omega,
    show 5 * (v + 1) - 3 = 5 * v + 2 by omega] at hs
  nlinarith

end SortVsCheck.Nand
