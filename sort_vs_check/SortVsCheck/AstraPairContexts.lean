module

public import Mathlib.Logic.Function.Basic

@[expose] public section

namespace SortVsCheck

private theorem bool_injective_of_values {f : Bool → Bool} (h : f false ≠ f true) :
    Function.Injective f := by
  intro a b hab
  cases a <;> cases b <;> first | rfl | exact (h hab).elim | exact (h hab.symm).elim

private theorem bool_xor_of_injective {f : Bool → Bool} (h : Function.Injective f)
    (b : Bool) : f b = xor (f false) b := by
  cases b with
  | false => simp
  | true =>
    have hn : f false ≠ f true := fun e => Bool.noConfusion (h e)
    cases h₀ : f false <;> cases h₁ : f true <;> simp_all

private theorem bool_bijective_of_injective {f : Bool → Bool} (h : Function.Injective f) :
    Function.Bijective f := by
  refine ⟨h, fun b => ⟨xor (f false) b, ?_⟩⟩
  rw [bool_xor_of_injective h]
  rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

/-- In a realization of the two majority cofactors through one fixed binary
gate, all three unary contexts are bijections on both slices, and all
three must change between slices. -/
theorem majority_contexts_bijective_change
    (G : Bool → Bool → Bool) (A B C : Bool → Bool → Bool)
    (h : ∀ t p q, C t (G (A t p) (B t q)) = if t then p || q else p && q) :
    (∀ t, Function.Bijective (A t) ∧ Function.Bijective (B t) ∧ Function.Bijective (C t)) ∧
      A false ≠ A true ∧ B false ≠ B true ∧ C false ≠ C true := by
  have ha (t : Bool) : Function.Injective (A t) := by
    apply bool_injective_of_values
    intro he
    have h₀ := h t false (!t)
    have h₁ := h t true (!t)
    rw [he,h₁] at h₀
    cases t <;> simp at h₀
  have hb (t : Bool) : Function.Injective (B t) := by
    apply bool_injective_of_values
    intro he
    have h₀ := h t (!t) false
    have h₁ := h t (!t) true
    rw [he,h₁] at h₀
    cases t <;> simp at h₀
  have hc (t : Bool) : Function.Injective (C t) := by
    apply bool_injective_of_values
    intro he
    have hconst (b : Bool) : C t b = C t false := by
      cases b
      · rfl
      · exact he.symm
    have h₀ := h t false false
    have h₁ := h t true true
    rw [hconst,hconst] at h₀ h₁
    simp at h₀ h₁
    rw [h₀] at h₁
    contradiction
  refine ⟨fun t => ⟨bool_bijective_of_injective (ha t),bool_bijective_of_injective (hb t),
    bool_bijective_of_injective (hc t)⟩,?_⟩
  let i := xor (A false false) (A true false)
  let j := xor (B false false) (B true false)
  let k := xor (C false false) (C true false)
  have shift (D : Bool → Bool → Bool) (hd : ∀ t, Function.Injective (D t)) (p : Bool) :
      D false (xor (xor (D false false) (D true false)) p) = D true p := by
    rw [bool_xor_of_injective (hd false) (xor (xor (D false false) (D true false)) p),
      bool_xor_of_injective (hd true) p]
    simp only [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
  have hnorm (p q : Bool) : xor k ((xor i p) && (xor j q)) = (p || q) := by
    have h₀ := h false (xor i p) (xor j q)
    change C false (G (A false (xor i p)) (B false (xor j q))) =
      ((xor i p) && (xor j q)) at h₀
    rw [shift A ha p,shift B hb q] at h₀
    have h₁ := h true p q
    change C true (G (A true p) (B true q)) = (p || q) at h₁
    rw [← h₁, ← h₀]
    rw [bool_xor_of_injective (hc true), bool_xor_of_injective (hc false)]
    unfold k
    generalize C false false = a
    generalize C true false = b
    generalize G (A true p) (B true q) = c
    rw [Bool.xor_comm a b]
    simp only [Bool.xor_assoc, ← Bool.xor_assoc a a, Bool.xor_self, Bool.false_xor]
  have hi : i = true := by
    cases he : i
    · have hh := hnorm false true
      have hh' := hnorm false false
      simp [he] at hh hh'
      rw [hh'] at hh
      contradiction
    · rfl
  have hj : j = true := by
    cases he : j
    · have hh := hnorm true false
      have hh' := hnorm false false
      simp [he] at hh hh'
      rw [hh'] at hh
      contradiction
    · rfl
  have hk : k = true := by
    have hh := hnorm false false
    simpa [hi,hj] using hh
  refine ⟨?_,?_,?_⟩
  · intro e
    change xor (A false false) (A true false) = true at hi
    rw [e] at hi
    simp at hi
  · intro e
    change xor (B false false) (B true false) = true at hj
    rw [e] at hj
    simp at hj
  · intro e
    change xor (C false false) (C true false) = true at hk
    rw [e] at hk
    simp at hk

end SortVsCheck
