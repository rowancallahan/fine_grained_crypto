module

public import SortVsCheck.Nand.BitKill
public import SortVsCheck.Nand.PerBit

/-!
# SIDE STATEMENT (NAND basis): three functions per zeroed key bit

`nandBitKill_three : NandBitKill (fun _ _ => 3) 0`, for every `n ≥ 2` (i.e. `n + 1 ≥ 3` keys)
and every width. Zeroing bit `j` of the last key (top `j` bits already `0`) kills three non-atoms
(`PerBit.nf_perbit_three` with `mo` = bit `j` of the smallest output key, and the witness wire
= bit `j` of the second smallest output key).

Multiplied out (`nandFamBound_three_bits`): `NandFamBound n w B → NandFamBound (n+1) w (B + 3w)`.
-/

@[expose] public section

namespace SortVsCheck.Nand
open Cslib.Circuits SortVsCheck BlockZero PerBit

open scoped Classical

theorem zeroOn_le {m : ℕ} (T : Finset (Fin m)) (z : Fin m → Bool) (p : Fin m)
    (h : z p = false) : zeroOn T z p = false := by
  simp [zeroOn, h]

/-- **Three per bit.** -/
theorem nandBitKill_three : NandBitKill (fun _ _ => 3) 0 := by
  intro n w j B hn _ hj hB S F hF hS hW
  set e := zeroTop n w j with he
  let jj : Fin w := ⟨j, hj⟩
  let x : Fin ((n + 1) * w) := pos (Fin.last n) jj
  let i0 : Fin (n + 1) := 0
  let i1 : Fin (n + 1) := ⟨1, by omega⟩
  have hi0 : (i0 : ℕ) = 0 := rfl
  have hi1 : (i1 : ℕ) = 1 := rfl
  have h0L : i0 ≠ Fin.last n := fun h => by
    have := congrArg Fin.val h; simp [i0] at this; omega
  have h1L : i1 ≠ Fin.last n := fun h => by
    have := congrArg Fin.val h; simp [i1] at this; omega
  have h10 : i1 ≠ i0 := fun h => by
    have := congrArg Fin.val h; simp [i1, i0] at this
  have epj : ∀ z i, e z (pos i jj) = z (pos i jj) := by
    intro z i; simp [he, zeroTop, zeroOn_Tj_pos, jj]
  have hzK : ∀ z (i : Fin (n + 1)), (∀ l, z (pos i l) = false) → Zp j (key (e z) i) := by
    intro z i hz k _
    exact zeroOn_le _ z _ (hz k)
  have hzL : ∀ z, z x = false → Zp j (key (e z) (Fin.last n)) := by
    intro z hz k hk
    change zeroOn (Tj n w j) z (pos (Fin.last n) k) = false
    rw [zeroOn_Tj_pos]
    by_cases hkj : (k : ℕ) < j
    · simp [hkj]
    · have : k = jj := Fin.ext (by simp only [jj]; omega)
      subst this; rw [if_neg (by simp [jj])]; exact hz
  -- the image family and the composed substitution
  have hcomp : S.image (precomp (zeroTop n w (j + 1))) =
      (S.image (precomp e)).image (precomp (fix0 x)) := by
    rw [Finset.image_image]
    congr 1
    funext f y
    simp only [Function.comp, precomp, he, zeroTop]
    rw [← zeroOn_Tj_upd hj]; rfl
  set mo : BF ((n + 1) * w) := fun z => F (e z) (pos i0 jj) with hmo
  set f1 : BF ((n + 1) * w) := fun z => F (e z) (pos i1 jj) with hf1
  have hmx : ∀ z, mo z = true → z x = true := by
    intro z hz
    by_contra h
    have h' : F (e z) (pos i0 jj) = false :=
      hF.bit_zero_of_one (e z) hj (Fin.last n) i0 (hzL z (by simpa using h)) hi0
    simp only [hmo] at hz; rw [h'] at hz; simp at hz
  -- two base points
  let z2 : Fin ((n + 1) * w) → Bool := fun p => decide (∀ l, p ≠ pos i0 l)
  have z2_0 : ∀ l, z2 (pos i0 l) = false := fun l => by simp [z2]
  have z2_ne : ∀ i, i ≠ i0 → ∀ l, z2 (pos i l) = true := by
    intro i hi l
    simp only [z2, decide_eq_true_eq]
    intro l' h
    exact hi (pos_injective h).1
  let Y : Fin ((n + 1) * w) → Bool := fun p => decide (∀ l, p ≠ pos i0 l ∧ p ≠ pos i1 l)
  have Y_0 : ∀ l, Y (pos i0 l) = false := fun l => by simp [Y]; exact ⟨l, by simp⟩
  have Y_1 : ∀ l, Y (pos i1 l) = false := fun l => by simp [Y]; exact ⟨l, by simp⟩
  have Y_ne : ∀ i, i ≠ i0 → i ≠ i1 → ∀ l, Y (pos i l) = true := by
    intro i hi hi' l
    simp only [Y, decide_eq_true_eq]
    intro l'
    exact ⟨fun h => hi (pos_injective h).1, fun h => hi' (pos_injective h).1⟩
  -- `mo` is not an atom
  have hmna : ¬Atom mo := by
    rintro (⟨b, hb⟩ | ⟨i, hi⟩)
    · have h1 : mo (fun _ => true) = true :=
        hF.all_true _ jj (fun i => by rw [epj]) i0
      have h0 : mo (fun _ => false) = false :=
        hF.bit_zero_of_one _ hj i0 i0 (hzK _ i0 fun _ => rfl) hi0
      rw [hb] at h1 h0; rw [h1] at h0; simp at h0
    · obtain ⟨a, b, rfl⟩ := pos_surjective i
      -- the point with a single `1` at `pos a b`; some key other than `a` is all zero
      obtain ⟨t, hta⟩ : ∃ t : Fin (n + 1), t ≠ a := by
        by_cases h : a = i0
        · exact ⟨i1, h ▸ h10⟩
        · exact ⟨i0, Ne.symm h⟩
      let z : Fin ((n + 1) * w) → Bool := fun p => decide (p = pos a b)
      have h0 : mo z = false := hF.bit_zero_of_one _ hj t i0
        (hzK _ t fun l => by simp [z]; exact fun h => hta (pos_injective h).1) hi0
      have := congrFun hi z
      rw [h0] at this; simp [z] at this
  have hmS : mo ∈ S.image (precomp e) :=
    (isWire_cmp e (zeroTop_atom n w j) (hW (pos i0 jj))).resolve_left hmna
  -- the witness `f1` at `z2`
  have hz2x : z2 x = true := z2_ne _ h0L.symm jj
  have hz2m : mo z2 = false := hF.bit_zero_of_one _ hj i0 i0 (hzK _ i0 z2_0) hi0
  have hf1_true : f1 z2 = true :=
    hF.bit_one_true _ jj i0 i1 hi1 (fun l => zeroOn_le _ _ _ (z2_0 l))
      (fun i hi => by rw [epj]; exact z2_ne i hi jj)
  have hf1_false : f1 (fix0 x z2) = false := by
    refine hF.bit_zero_of_two _ hj (Fin.last n) i0 i1 h0L.symm
      (hzL _ (by simp [fix0, x])) (hzK _ i0 fun l => ?_) hi1
    simp only [fix0, x]
    rw [Function.update_of_ne (fun h => h0L (pos_injective h).1)]
    exact z2_0 l
  have hf1x : f1 ≠ fun z => z x := by
    intro h
    have hY : f1 Y = false :=
      hF.bit_zero_of_two _ hj i0 i1 i1 h10.symm (hzK _ i0 Y_0) (hzK _ i1 Y_1) hi1
    rw [h] at hY
    change Y x = false at hY
    have : Y x = true := Y_ne _ h0L.symm h1L.symm jj
    rw [this] at hY; simp at hY
  have h3 := nf_perbit_three (nsl_twoKey (nandNsl_cmp e (zeroTop_atom n w j) hS)) hmS hmx hmna
    ⟨z2, hz2x, hz2m, f1, isWire_cmp e (zeroTop_atom n w j) (hW (pos i1 jj)), hf1x,
      by rw [hf1_true, hf1_false]; simp⟩
  have h1 := hB S F hF hS hW
  rw [hcomp] at h1
  change B ≤ TwoKey.NF _ at h1
  change B + 3 ≤ TwoKey.NF _
  omega

/-- **Multiplied out.** Adding a key costs at least `3w` functions (`n ≥ 2`). -/
theorem nandFamBound_three_bits {n w B : ℕ} (hn : 2 ≤ n) (h : NandFamBound n w B) :
    NandFamBound (n + 1) w (B + 3 * w) := by
  have := bitBound_down nandBitKill_three hn (Nat.zero_le w) h w le_rfl
  rw [Nat.sub_self, ← Finset.range_eq_Ico] at this
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at this
  exact bitBound_zero.1 (by simpa [mul_comm] using this)

/-- **PROVED.** Every NAND sorter on `n ≥ 2` keys of `w ≥ 1` bits has at least `3nw - w - 1`
gates (`5w - 1` for two keys, `3w` per further key). -/
theorem nand_sorter_perbit {n w : ℕ} (hn : 2 ≤ n) (hw : 1 ≤ w)
    (C : Circuit nandSig (n * w) (n * w)) (hC : Sorts nandI C) :
    3 * n * w ≤ C.size + w + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 + k := ⟨n - 2, by omega⟩
  have hk : ∀ k : ℕ, NandFamBound (2 + k) w (5 * w - 1 + k * (3 * w)) := by
    intro k
    induction k with
    | zero => simpa using nandFamBound_two hw
    | succ k ih =>
      have := nandFamBound_three_bits (by omega) ih
      rw [show 2 + (k + 1) = 2 + k + 1 by omega,
        show 5 * w - 1 + (k + 1) * (3 * w) = 5 * w - 1 + k * (3 * w) + 3 * w by ring]
      exact this
  have hb := size_of_nandFamBound (hk k) C hC
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  rw [show 5 * (v + 1) - 1 = 5 * v + 4 by omega] at hb
  nlinarith

end SortVsCheck.Nand
