module

public import SortVsCheck.Nand.KeyKill
public import SortVsCheck.Nand.Width
public import SortVsCheck.KeyZero

/-!
# SIDE STATEMENT (NAND basis): key-kill split into per-bit steps

`BitBound n w j B`: every NAND-closed family containing the outputs of a sorter of `n + 1` keys of
`w` bits, after the top `j` bits (positions `0 .. j-1`, bit `0` = most significant) of the last key
are set to the constant `false`, has at least `B` non-atom members.  `BitBound n w 0 B` is
`NandFamBound (n+1) w B`; `BitBound n w w B` follows from `NandFamBound n w B` (`n ≥ 2`).

OPEN `NandBitKill c w0`: zeroing one more bit (position `j`) costs `c w j` more functions.
If `5w - K ≤ Σ_{j<w} c w j` this gives `NandKeyKill K w0`.
-/

@[expose] public section

namespace SortVsCheck.Nand
open Cslib.Circuits SortVsCheck BlockZero

open scoped Classical

/-- Substitution setting the top `j` bits of the last key to `false`. -/
def zeroTop (n w j : ℕ) (z : Fin ((n + 1) * w) → Bool) : Fin ((n + 1) * w) → Bool :=
  zeroOn (Tj n w j) z

theorem zeroTop_atom (n w j : ℕ) (p : Fin ((n + 1) * w)) :
    Atom (fun z => zeroTop n w j z p) := zeroOn_atom _ p

def BitBound (n w j B : ℕ) : Prop :=
  ∀ (S : Finset (BF ((n + 1) * w))) (F : (Fin ((n + 1) * w) → Bool) → Fin ((n + 1) * w) → Bool),
    IsSort F → NSL S → (∀ p, IsWire S (fun z => F z p)) →
      B ≤ M (S.image (precomp (zeroTop n w j)))

/-- **OPEN.** Zeroing bit `j` of the last key costs `c w j` more functions. -/
def NandBitKill (c : ℕ → ℕ → ℕ) (w0 : ℕ) : Prop :=
  ∀ n w j B : ℕ, 2 ≤ n → w0 ≤ w → j < w → BitBound n w (j + 1) B → BitBound n w j (B + c w j)

theorem zeroTop_zero (n w : ℕ) : zeroTop n w 0 = id := by
  funext z p
  have : Tj n w 0 = ∅ := by
    ext p; simp [mem_Tj]
  simp [zeroTop, zeroOn, this]

theorem bitBound_zero {n w B : ℕ} : BitBound n w 0 B ↔ NandFamBound (n + 1) w B := by
  unfold BitBound NandFamBound
  have e : ∀ S : Finset (BF ((n + 1) * w)), S.image (precomp (zeroTop n w 0)) = S := by
    intro S
    rw [zeroTop_zero]
    have : precomp (id : (Fin ((n + 1) * w) → Bool) → _) = id := by
      funext f y; rfl
    rw [this, Finset.image_id]
  simp only [e]

theorem bitBound_full {n w B : ℕ} (hn : 2 ≤ n) (h : NandFamBound n w B) : BitBound n w w B := by
  intro S F hF hS hW
  have e : S.image (precomp (embK n w)) =
      (S.image (precomp (zeroTop n w w))).image (precomp (embK n w)) := by
    rw [Finset.image_image]
    congr 1
    funext f y
    simp only [Function.comp, precomp, zeroTop]
    rw [zeroOn_embK]
  have h1 : B ≤ M (S.image (precomp (embK n w))) := by
    refine h _ (dropMin F) hF.dropMin (nandNsl_cmp _ (embK_atom n w) hS) ?_
    intro p
    obtain ⟨i, l, rfl⟩ := pos_surjective p
    rw [dropMin_pos]
    exact isWire_cmp _ (embK_atom n w) (hW _)
  have h2 := M_image_add_le (embK n w) (embK_atom n w) (S.image (precomp (zeroTop n w w)))
    ∅ (Finset.empty_subset _) (by simp) (by simp)
  rw [← e] at h2
  simp only [Finset.card_empty] at h2
  omega

theorem bitBound_mono {n w j B B' : ℕ} (h : BitBound n w j B) (hB : B' ≤ B) : BitBound n w j B' :=
  fun S F hF hS hW => hB.trans (h S F hF hS hW)

theorem bitBound_down {c : ℕ → ℕ → ℕ} {w0 n w B : ℕ} (hk : NandBitKill c w0) (hn : 2 ≤ n)
    (hw : w0 ≤ w) (hB : NandFamBound n w B) :
    ∀ d, d ≤ w → BitBound n w (w - d) (B + ∑ i ∈ Finset.Ico (w - d) w, c w i)
  | 0, _ => by simpa using bitBound_full hn hB
  | d + 1, hd => by
    have ih := bitBound_down hk hn hw hB d (by omega)
    have h := hk n w (w - (d + 1)) _ hn hw (by omega) (by
      rw [show w - (d + 1) + 1 = w - d by omega]; exact ih)
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : w - (d + 1) < w),
      show w - (d + 1) + 1 = w - d by omega]
    rw [← add_assoc, add_comm B (c w _), add_assoc] at *
    simpa [add_comm, add_left_comm, add_assoc] using h

theorem nandKeyKill_of_bitKill {c : ℕ → ℕ → ℕ} {w0 K : ℕ} (hk : NandBitKill c w0)
    (hs : ∀ w, w0 ≤ w → 5 * w - K ≤ ∑ j ∈ Finset.range w, c w j) : NandKeyKill K w0 := by
  intro n w B hn hw h
  have := bitBound_down hk hn hw h w le_rfl
  rw [Nat.sub_self, ← Finset.range_eq_Ico] at this
  exact bitBound_zero.1 (bitBound_mono this (by have := hs w hw; omega))

/-- Per-bit gains: `5` for every bit but the last, `4` for the last. -/
def c5 (w j : ℕ) : ℕ := if j + 1 = w then 4 else 5

theorem c5_sum (w : ℕ) : 5 * w - 1 ≤ ∑ j ∈ Finset.range w, c5 w j := by
  cases w with
  | zero => simp
  | succ v =>
    rw [Finset.sum_range_succ]
    have : ∑ j ∈ Finset.range v, c5 (v + 1) j = ∑ j ∈ Finset.range v, 5 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have := Finset.mem_range.1 hj
      simp [c5]; omega
    rw [this]
    simp [c5]
    omega

theorem strictSeparationNand_of_bitKill {w0 n w : ℕ} (h : NandBitKill c5 w0) (hn : 2 ≤ n)
    (hw : 1 ≤ w) (hw0 : w0 ≤ w) : StrictSeparationNand n w :=
  strictSeparationNand_of_keyKill (nandKeyKill_of_bitKill h fun w _ => c5_sum w) hn hw hw0

end SortVsCheck.Nand
