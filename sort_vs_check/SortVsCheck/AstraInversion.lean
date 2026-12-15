module

public import SortVsCheck.Reduction
public import SortVsCheck.FineGrained

/-! # Inversion by choosing a representative of each output fiber -/

@[expose] public section

namespace SortVsCheck

open Cslib.Circuits FineGrained

variable {σ : Signature} {I : Interpretation σ Bool} {a b n w : ℕ}
    {S : ℕ} {ε : ℚ} {f : Circuit σ a b} {A : Circuit σ b a}

/-- A circuit that chooses a preimage on the range inverts all inputs, regardless of collisions. -/
theorem FineGrained.inversion_count_of_section
    (h : ∀ y ∈ Set.range (f.eval I), f.eval I (A.eval I y) = y) :
    (Finset.univ.filter fun x => Inverts I f A x).card = 2 ^ a := by
  have hall : (Finset.univ.filter fun x => Inverts I f A x) = Finset.univ :=
    Finset.filter_true_of_mem fun x _ => h _ ⟨x, rfl⟩
  rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Exact security threshold in the presence of an affordable section on the image. -/
theorem FineGrained.secure_iff_of_section (hs : A.size ≤ S)
    (h : ∀ y ∈ Set.range (f.eval I), f.eval I (A.eval I y) = y) :
    OneWaySecure I f S ε ↔ 1 ≤ ε := by
  constructor
  · intro hsec
    have he := hsec A hs
    rw [inversion_count_of_section h] at he
    push_cast at he
    have hp : (0 : ℚ) < 2 ^ a := by positivity
    nlinarith
  · intro he B _
    have hc := Finset.card_filter_le (Finset.univ : Finset (Fin a → Bool)) (Inverts I f B)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hc
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) he)
    exact_mod_cast hc

variable {C : Circuit σ (n * w) (n * w)}

/-- The output is sorted, so uniqueness of sorted rearrangements makes it a fixed point. -/
theorem Sorts.idempotent (h : Sorts I C) : ∀ x, C.eval I (C.eval I x) = C.eval I x :=
  fun x => (h.eval_eq_self_iff _).mpr (h x).2

/-- No gates are needed to invert sorting, even when there are repeated keys. -/
theorem Sorts.identity_section (h : Sorts I C) :
    ∀ y ∈ Set.range (C.eval I), C.eval I ((Circuit.id σ (n*w)).eval I y) = y := by
  rintro _ ⟨x, rfl⟩
  simpa using h.idempotent x

theorem Sorts.identity_inversion_count (h : Sorts I C) :
    (Finset.univ.filter fun x => Inverts I C (Circuit.id σ (n*w)) x).card = 2 ^ (n*w) :=
  inversion_count_of_section h.identity_section

theorem Sorts.secure_iff (h : Sorts I C) : OneWaySecure I C S ε ↔ 1 ≤ ε :=
  secure_iff_of_section (Nat.zero_le _) h.identity_section

/-- A predicate accepting the all-ones string has a one-gate section. Choose a rejecting
input if there is one, then replace its zero bits by copies of the supplied decision bit.
The remaining positions all share a single constant gate. -/
theorem FineGrained.predicate_section
    {P : Circuit (fullSignature 2 Bool) a 1} (h : P.eval B2 (fun _ => true) 0 = true) :
    ∃ D : Circuit (fullSignature 2 Bool) 1 a, D.size ≤ 1 ∧
      ∀ y ∈ Set.range (P.eval B2), P.eval B2 (D.eval B2 y) = y := by
  have hx : ∃ v, (∃ x, P.eval B2 x 0 = false) → P.eval B2 v 0 = false := by
    by_cases he : ∃ x, P.eval B2 x 0 = false
    · exact ⟨he.choose, fun _ => he.choose_spec⟩
    · exact ⟨fun _ => true, fun hh => (he hh).elim⟩
  obtain ⟨v, hv⟩ := hx
  let d : Fin a → (Fin 1 → Bool) → Bool := fun i y => v i || y 0
  have hs : Synthesis B2 (inputs 1) (Set.range d) 1 := by
    have hi : Synthesis B2 (inputs 1) (inputs 1) 0 := Synthesis.of_subset Set.Subset.rfl
    refine (hi.union (basisCosts_B2.const _)).mono Set.Subset.rfl ?_ le_rfl
    rintro _ ⟨i, rfl⟩
    cases e : v i
    · exact Or.inl ⟨0, by simp [d, e]⟩
    · exact Or.inr (by simp [d, e])
  obtain ⟨D, hD, hsD⟩ := hs.exists_circuit_outputs
  refine ⟨D, hsD, ?_⟩
  rintro _ ⟨x, rfl⟩
  rw [hD]
  funext j
  rw [Subsingleton.elim j 0]
  cases e : P.eval B2 x 0
  · simpa [d, e] using hv ⟨x, e⟩
  · simpa [d, e] using h

/-- Inverting a sortedness checker requires at most one gate, at every key shape. -/
theorem ChecksSorted.secure_iff {K : Circuit (fullSignature 2 Bool) (n*w) 1}
    (hK : ChecksSorted B2 K) (hS : 1 ≤ S) : OneWaySecure B2 K S ε ↔ 1 ≤ ε := by
  have h := (hK (fun _ => true)).mpr (fun _ _ _ => le_rfl)
  obtain ⟨D, hs, hd⟩ := predicate_section h
  exact secure_iff_of_section (hs.trans hS) hd

end SortVsCheck
