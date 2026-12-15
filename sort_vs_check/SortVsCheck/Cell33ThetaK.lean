module

public import SortVsCheck.Cell33ThetaJ

/-!
# Cell `(3,3)` THETA, part K: the three top outputs of a sorter
-/

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits
open scoped Classical

namespace Theta
open BlockZero

section
variable {w : ℕ}

/-- The three top bits. -/
def TtS (w : ℕ) : Finset (Fin (3 * (w + 2))) := {pos 0 0, pos 1 0, pos 2 0}

theorem pos_ne_01 : (pos 0 0 : Fin (3 * (w + 2))) ≠ pos 1 0 := fun h =>
  absurd (pos_eq_iff.1 h).1 (by decide)
theorem pos_ne_02 : (pos 0 0 : Fin (3 * (w + 2))) ≠ pos 2 0 := fun h =>
  absurd (pos_eq_iff.1 h).1 (by decide)
theorem pos_ne_12 : (pos 1 0 : Fin (3 * (w + 2))) ≠ pos 2 0 := fun h =>
  absurd (pos_eq_iff.1 h).1 (by decide)

theorem TtS_card : (TtS w).card = 3 := by
  unfold TtS
  rw [Finset.card_insert_of_notMem (by simp [pos_ne_01, pos_ne_02]),
    Finset.card_pair pos_ne_12]

theorem mem_TtS {p : Fin (3 * (w + 2))} : p ∈ TtS w ↔ ∃ i : Fin 3, pos i 0 = p := by
  unfold TtS
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

theorem thr_TtS (k : ℕ) (z : Fin (3 * (w + 2)) → Bool) :
    thrOn (TtS w) k z = decide (k ≤ (z (pos 0 0)).toNat + (z (pos 1 0)).toNat +
      (z (pos 2 0)).toNat) :=
  thrOn_three pos_ne_01 pos_ne_02 pos_ne_12 k z

theorem topA {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool} (hF : IsSort F)
    (z : Fin (3 * (w + 2)) → Bool) : F z (pos 0 0) = thrOn (TtS w) 3 z := by
  have h := hF.top_and (Finset.univ : Finset (Fin 3)) 0 (by simp) z
  rw [zero_univ] at h
  rw [h, thr_TtS]
  have e : decide (∀ t ∈ (Finset.univ : Finset (Fin 3)), z (pos t 0) = true) =
      (z (pos 0 0) && z (pos 1 0) && z (pos 2 0)) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    simp [Fin.forall_fin_succ, and_assoc]
  rw [e]
  generalize z (pos 0 0) = a
  generalize z (pos 1 0) = b
  generalize z (pos 2 0) = c
  cases a <;> cases b <;> cases c <;> rfl

theorem topO {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool} (hF : IsSort F)
    (z : Fin (3 * (w + 2)) → Bool) : F z (pos 2 0) = thrOn (TtS w) 1 z := by
  have h := hF.top_or (Finset.univ : Finset (Fin 3)) 2 (by simp) z
  rw [zero_univ] at h
  rw [h, thr_TtS]
  have e : decide (∃ t ∈ (Finset.univ : Finset (Fin 3)), z (pos t 0) = true) =
      (z (pos 0 0) || z (pos 1 0) || z (pos 2 0)) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    simp [Fin.exists_fin_succ, or_assoc]
  rw [e]
  generalize z (pos 0 0) = a
  generalize z (pos 1 0) = b
  generalize z (pos 2 0) = c
  cases a <;> cases b <;> cases c <;> rfl

theorem topM {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool} (hF : IsSort F)
    (z : Fin (3 * (w + 2)) → Bool) : F z (pos 1 0) = thrOn (TtS w) 2 z := by
  have h := hF.top z 1
  rw [thr_TtS]
  rw [Finset.card_filter, Fin.sum_univ_three] at h
  cases hF1 : F z (pos 1 0) <;> rw [hF1] at h <;>
    cases hz0 : z (pos 0 0) <;> cases hz1 : z (pos 1 0) <;> cases hz2 : z (pos 2 0) <;>
    simp_all

end

end Theta
end SortVsCheck
