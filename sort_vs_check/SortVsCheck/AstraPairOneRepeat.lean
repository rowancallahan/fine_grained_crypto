module

public import SortVsCheck.AstraPairTwoCuts
public import SortVsCheck.AstraPairFirstXor

@[expose] public section

namespace SortVsCheck
open scoped Classical BigOperators

/-- Three formula regions, with two uses of the second cut and just one
repeated raw input, cannot compute the canonical nested majority. -/
theorem canonicalTwoPair_one_repeat_two_cones_impossible
    (H : PairFormula (Fin 5)) (J : PairFormula (Option (Fin 5)))
    (F : PairFormula (Option (Option (Fin 5))))
    (x : Fin 5) (hnt : ¬Triv (fun z => H.eval z)) (hJ : F.reads none ≤ 2)
    (hraw : ∀ i, H.reads i + J.reads (some i) + F.reads (some (some i)) =
      if i = x then 2 else 1)
    (hcompute : ∀ z : Fin 5 → Bool,
      let w : Option (Fin 5) → Bool := fun i => i.elim (H.eval z) z
      F.eval (fun i => i.elim (J.eval w) w) = canonicalTwoPair z) : False := by
  let E := Finset.univ.filter (fun i : Fin 5 =>
    0 < J.reads (some i) + F.reads (some (some i)))
  let D (z : Fin 5 → Bool) (b : Bool) :=
    let w : Option (Fin 5) → Bool := fun i => i.elim b z
    F.eval (fun i => i.elim (J.eval w) w)
  have hsupport (z w : Fin 5 → Bool) (hz : ∀ i ∈ E, z i = w i) : D z = D w := by
    funext b
    let R (z : Fin 5 → Bool) (i : Option (Fin 5)) := i.elim b z
    have hinner : J.eval (R z) = J.eval (R w) := by
      apply J.eval_eq_of_agree_reads
      intro i hi
      cases i with
      | none => rfl
      | some j => exact hz j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩)
    change F.eval (fun i => i.elim (J.eval (R z)) (R z)) =
      F.eval (fun i => i.elim (J.eval (R w)) (R w))
    apply F.eval_eq_of_agree_reads
    intro i hi
    cases i with
    | none => exact hinner
    | some j =>
      cases j with
      | none => rfl
      | some j => exact hz j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩)
  have hbudget (i : Fin 5) : H.reads i + (if i ∈ E then 1 else 0) ≤ if i = x then 2 else 1 := by
    have hr := hraw i
    by_cases he : i ∈ E
    · have hh := (Finset.mem_filter.mp he).2
      simp only [he,ite_true]
      omega
    · simp only [he,ite_false]
      omega
  obtain ⟨s,k,hs,hsE,hxE,hg,hxor⟩ :=
    canonicalTwoPair_first_cone_xor H E D hsupport hcompute x hnt hbudget
  have hxpos : 0 < H.reads x := by
    by_contra hn
    let a : Fin 5 → Bool := fun _ => false
    let b : Fin 5 → Bool := fun i => decide (i = x)
    have he : H.eval a = H.eval b := by
      apply H.eval_eq_of_agree_reads
      intro i hi
      have hix : i ≠ x := by rintro rfl; omega
      simp [a,b,hix]
    rw [hxor,hxor] at he
    simp [a,b,hs] at he
  have hspos : 0 < H.reads s := by
    by_contra hn
    let a : Fin 5 → Bool := fun _ => false
    let b : Fin 5 → Bool := fun i => decide (i = s)
    have he : H.eval a = H.eval b := by
      apply H.eval_eq_of_agree_reads
      intro i hi
      have his : i ≠ s := by rintro rfl; omega
      simp [a,b,his]
    rw [hxor,hxor] at he
    simp [a,b,hs.symm] at he
  have hsum := H.gateCount_add_one_eq_sum_reads
  have hcard : (∑ i : Fin 5, H.reads i) = 2 := by omega
  let U := ((Finset.univ : Finset (Fin 5)).erase x).erase s
  have hdecomp : (∑ i ∈ U, H.reads i) + H.reads s + H.reads x = 2 := by
    have h₁ := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin 5))) H.reads
      (Finset.mem_univ x)
    have h₂ := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin 5)).erase x)
      H.reads (Finset.mem_erase.mpr ⟨hs,Finset.mem_univ s⟩)
    change (∑ i ∈ U, H.reads i) + H.reads s =
      ∑ i ∈ (Finset.univ : Finset (Fin 5)).erase x, H.reads i at h₂
    omega
  have hHreads (i : Fin 5) : H.reads i = if i = x ∨ i = s then 1 else 0 := by
    by_cases hi : i = x ∨ i = s
    · rcases hi with rfl | rfl <;> simp_all <;> omega
    · have hi' : i ∈ U := by simpa [U,and_comm,not_or] using hi
      have hle := Finset.single_le_sum (f := H.reads) (fun _ _ => Nat.zero_le _) hi'
      simp [hi]
      omega
  have hremaining (i : Fin 5) :
      J.reads (some i) + F.reads (some (some i)) = if i = s then 0 else 1 := by
    have hh := hraw i
    rw [hHreads] at hh
    by_cases hix : i = x
    · subst i; simp [hs.symm] at hh ⊢; omega
    · by_cases his : i = s
      · subst i; simp [hs] at hh ⊢; omega
      · simp [hix,his] at hh ⊢; omega
  apply canonicalTwoPair_two_cuts_impossible J F hs.symm hJ hremaining k
  intro z
  have hc := hcompute z
  dsimp only at hc
  rwa [hxor] at hc

end SortVsCheck
