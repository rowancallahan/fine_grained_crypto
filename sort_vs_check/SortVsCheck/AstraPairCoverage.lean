module

public import SortVsCheck.AstraPairContexts

@[expose] public section

namespace SortVsCheck

/-- The XOR of a binary Boolean function on the four inputs. -/
def boolMixed (G : Bool → Bool → Bool) : Bool :=
  xor (xor (G false false) (G false true)) (xor (G true false) (G true true))

private theorem injective_bool_xor {D : Bool → Bool} (hD : Function.Injective D)
    (a b : Bool) : xor (D a) (D b) = xor a b := by
  by_cases h : a = b
  · subst b
    simp
  · have hn : D a ≠ D b := fun e => h (hD e)
    have xor_true {u v : Bool} (huv : u ≠ v) : xor u v = true := by
      cases u <;> cases v <;> simp_all
    exact (xor_true hn).trans (xor_true h).symm

private theorem injective_bool_reindex_xor {D : Bool → Bool} (hD : Function.Injective D)
    (f : Bool → Bool) : xor (f (D false)) (f (D true)) = xor (f false) (f true) := by
  have h : D false ≠ D true := fun e => Bool.noConfusion (hD e)
  cases h₀ : D false <;> cases h₁ : D true <;> simp_all [Bool.xor_comm]

/-- Independent bijective re-encodings of the inputs and output preserve
the mixed Boolean derivative. -/
theorem boolMixed_bijective_contexts (G : Bool → Bool → Bool) (A B C : Bool → Bool)
    (hA : Function.Bijective A) (hB : Function.Bijective B) (hC : Function.Bijective C) :
    boolMixed (fun p q => C (G (A p) (B q))) = boolMixed G := by
  unfold boolMixed
  simp only [injective_bool_xor hC.1, injective_bool_reindex_xor hB.1]
  exact injective_bool_reindex_xor hA.1 (fun p => xor (G p false) (G p true))

/-- If the three contexts at a row separately occur on majority witness
rows, the composed function at that row has nonzero mixed derivative.
The three matching witness rows may differ. -/
theorem majority_contexts_coverage {ι : Type*}
    (G : Bool → Bool → Bool) (A B C : ι → Bool → Bool) (witness : Bool → ι)
    (h : ∀ t p q, C (witness t) (G (A (witness t) p) (B (witness t) q)) =
      if t then p || q else p && q)
    (r : ι) (hA : ∃ t, A r = A (witness t)) (hB : ∃ t, B r = B (witness t))
    (hC : ∃ t, C r = C (witness t)) :
    boolMixed (fun p q => C r (G (A r p) (B r q))) = true := by
  have hw := (majority_contexts_bijective_change G
    (A ∘ witness) (B ∘ witness) (C ∘ witness) h).1
  have hg : boolMixed G = true := by
    have hder := boolMixed_bijective_contexts G _ _ _ (hw false).1
      (hw false).2.1 (hw false).2.2
    rw [← hder]
    unfold boolMixed
    simp [h]
  obtain ⟨a,ha⟩ := hA
  obtain ⟨b,hb⟩ := hB
  obtain ⟨c,hc⟩ := hC
  exact (boolMixed_bijective_contexts G _ _ _ (ha.symm ▸ (hw a).1)
    (hb.symm ▸ (hw b).2.1) (hc.symm ▸ (hw c).2.2)).trans hg

end SortVsCheck
