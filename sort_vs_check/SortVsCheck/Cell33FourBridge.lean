module

public import SortVsCheck.Cell33FourInput

/-! # The four-input truth tables for the width-two restriction -/

@[expose] public section

namespace SortVsCheck
open scoped Classical

/-- Inputs in order are the low bits of the two zero-prefixed keys, then the
low and high bits of the remaining key. -/
def fourInputMin (z : Fin 4 → Bool) : Bool :=
  if z 3 then z 0 && z 1 else z 0 && z 1 && z 2

/-- The middle output key's low bit. -/
def fourInputMid (z : Fin 4 → Bool) : Bool :=
  if z 3 then z 0 || z 1 else (z 0 && z 1) || (z 2 && (z 0 || z 1))

/-- The largest output key's low bit. -/
def fourInputMax (z : Fin 4 → Bool) : Bool :=
  if z 3 then z 2 else z 0 || z 1 || z 2

/-- The family lower bound on the three four-input truth tables. -/
def Four8 : Prop :=
  ∀ S : Finset (BF 4), SL S → IsWire S fourInputMin → IsWire S fourInputMid →
    IsWire S fourInputMax → 8 ≤ N S

/-- The canonical input keys are `(0,a)`, `(0,b)`, and `(y,c)`. -/
def fourInputKey (z : Fin 4 → Bool) (i : Fin 3) (j : Fin 2) : Bool :=
  ![![false, z 0], ![false, z 1], ![z 3, z 2]] i j

private def fourInputSorted (z : Fin 4 → Bool) : Fin (3 * 2) → Bool :=
  ofKeys fun i => ![![false, fourInputMin z], ![false, fourInputMid z],
    ![z 3, fourInputMax z]] i

/-- Wire the four free bits into the input keys in order `π 0, π 1, π 2`. -/
def fourInputEmbed (π : Equiv.Perm (Fin 3)) (z : Fin 4 → Bool) :
    Fin (3 * 2) → Bool :=
  ofKeys fun i => fourInputKey z (π.symm i)

/-- The canonical restriction. Other choices of the zero-prefixed keys use
`fourInputEmbed π` for a permutation of the keys. -/
def ρ : (Fin 4 → Bool) → (Fin 6 → Bool) :=
  fourInputEmbed 1

private theorem fourInput_sorted_check :
    ∀ z : Fin 4 → Bool,
      Rearrangement (fourInputEmbed 1 z) (fourInputSorted z) ∧
        SortedKeys (fourInputSorted z) := by decide +kernel

private theorem fourInputEmbed_atom (π : Equiv.Perm (Fin 3)) (p : Fin (3 * 2)) :
    Atom (fun z => fourInputEmbed π z p) := by
  obtain ⟨i, j, rfl⟩ := pos_surjective (n := 3) (w := 2) p
  simp only [fourInputEmbed, ofKeys_pos]
  generalize π.symm i = k
  fin_cases k <;> fin_cases j
  · exact Or.inl ⟨false, rfl⟩
  · exact Or.inr ⟨0, rfl⟩
  · exact Or.inl ⟨false, rfl⟩
  · exact Or.inr ⟨1, rfl⟩
  · exact Or.inr ⟨3, rfl⟩
  · exact Or.inr ⟨2, rfl⟩

private theorem fourInputEmbed_sorted (π : Equiv.Perm (Fin 3)) (z : Fin 4 → Bool) :
    Rearrangement (fourInputEmbed π z) (fourInputSorted z) ∧ SortedKeys (fourInputSorted z) := by
  obtain ⟨⟨σ, hσ⟩, hs⟩ := fourInput_sorted_check z
  refine ⟨⟨σ.trans π, fun i => ?_⟩, hs⟩
  rw [hσ i]
  funext j
  simp only [key, fourInputEmbed, ofKeys_pos, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

private theorem two_keys_perm (i j : Fin 3) (hij : i ≠ j) :
    ∃ π : Equiv.Perm (Fin 3), π 0 = i ∧ π 1 = j := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 i
  have hσ : σ 0 = i := Equiv.swap_apply_left _ _
  have hne : (1 : Fin 3) ≠ 0 := by decide
  have hpre : σ.symm j ≠ 0 := by
    intro h
    have he := congrArg σ h
    rw [σ.apply_symm_apply, hσ] at he
    exact hij he.symm
  refine ⟨(Equiv.swap 1 (σ.symm j)).trans σ, ?_, ?_⟩
  · change σ (Equiv.swap 1 (σ.symm j) 0) = i
    rw [Equiv.swap_apply_of_ne_of_ne hne.symm hpre.symm, hσ]
  · change σ (Equiv.swap 1 (σ.symm j) 1) = j
    rw [Equiv.swap_apply_left, σ.apply_symm_apply]

/-- The atomically rewired family contains all three residual output functions. -/
theorem fourInputEmbed_residual {S : Finset (BF 6)}
    {F : (Fin 6 → Bool) → Fin 6 → Bool} (hF : IsSort (n := 3) (w := 2) F)
    (hS : SL S) (hW : ∀ p, IsWire S (fun z => F z p)) (π : Equiv.Perm (Fin 3)) :
    let T := S.image (precomp (fourInputEmbed π))
    SL T ∧ IsWire T fourInputMin ∧ IsWire T fourInputMid ∧ IsWire T fourInputMax := by
  let e := fourInputEmbed π
  have he := fourInputEmbed_atom π
  have hf (z : Fin 4 → Bool) : F (e z) = fourInputSorted z := by
    obtain ⟨hr, hs⟩ := fourInputEmbed_sorted π z
    exact sorted_rearrangement_unique (hF (e z)).2 hs (hF (e z)).1 hr
  have hV (r : Fin 3) :
      IsWire (S.image (precomp e)) (fun z => fourInputSorted z (pos (w := 2) r 1)) := by
    have hw := isWire_cmp e he (hW (pos (w := 2) r 1))
    have hfun : precomp e (fun z => F z (pos (w := 2) r 1)) =
        (fun z => fourInputSorted z (pos (w := 2) r 1)) := by
      funext z
      change F (e z) (pos (w := 2) r 1) = _
      rw [hf]
    rwa [hfun] at hw
  refine ⟨sl_cmp e he hS, ?_, ?_, ?_⟩
  · simpa [fourInputSorted] using hV 0
  · simpa [fourInputSorted] using hV 1
  · simpa [fourInputSorted] using hV 2

/-- The canonical restriction as a family on four input bits. -/
theorem fourInput_residual {S : Finset (BF 6)}
    {F : (Fin 6 → Bool) → Fin 6 → Bool} (hF : IsSort (n := 3) (w := 2) F)
    (hS : SL S) (hW : ∀ p, IsWire S (fun z => F z p)) :
    let T := S.image (precomp ρ)
    SL T ∧ IsWire T fourInputMin ∧ IsWire T fourInputMid ∧ IsWire T fourInputMax :=
  fourInputEmbed_residual hF hS hW 1

/-- Any lower bound of eight classes for the three truth tables applies to
every two-top-zero restriction of a width-two three-key sorter family. -/
theorem fourInputLowerOpen_of_tables (H : Four8) : FourInputLowerOpen := by
  intro S F hF hS hW i j hij
  obtain ⟨π, hi, hj⟩ := two_keys_perm i j hij
  let e := fourInputEmbed π
  have he := fourInputEmbed_atom π
  have hzero (z : Fin 4 → Bool) :
      upd (pos i 0) false (upd (pos j 0) false (e z)) = e z := by
    have hi' : π.symm i = 0 := by rw [← hi, π.symm_apply_apply]
    have hj' : π.symm j = 1 := by rw [← hj, π.symm_apply_apply]
    have hi0 : e z (pos i 0) = false := by simp [e, fourInputEmbed, fourInputKey, hi']
    have hj0 : e z (pos j 0) = false := by simp [e, fourInputEmbed, fourInputKey, hj']
    rw [upd_eq_self hj0, upd_eq_self hi0]
  have himage : (twoTopZero S i j).image (precomp e) = S.image (precomp e) := by
    unfold twoTopZero
    rw [Finset.image_image, Finset.image_image]
    congr 1
    funext f z
    change f (upd (pos i 0) false (upd (pos j 0) false (e z))) = f (e z)
    rw [hzero]
  obtain ⟨hSL, hmin, hmid, hmax⟩ := fourInputEmbed_residual hF hS hW π
  have hbound := H _ hSL hmin hmid hmax
  change 8 ≤ N (S.image (precomp e)) at hbound
  rw [← himage] at hbound
  exact hbound.trans (N_cmp_le e he _)

/-- The four-input truth tables suffice for the width-two bound of fourteen classes. -/
theorem sortFamBound_three_two_of_four8 (H : Four8) : SortFamBound 3 2 14 :=
  sortFamBound_three_two_of_fourInput (fourInputLowerOpen_of_tables H)

end SortVsCheck
