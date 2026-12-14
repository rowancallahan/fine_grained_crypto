import OAI.LinearAlgebra.MatrixExponent.Diagram.Permute

namespace Ext
open OAI.LinearAlgebra.MatrixExponent
open scoped Classical

theorem length_flatten {a : Wire} : ∀ (w : ℕ) (x : Val (tree w a)), (flatten w x).length = 2 ^ w
  | 0, x => rfl
  | w + 1, x => by
    simp only [flatten, List.length_append, length_flatten w, pow_succ]
    ring

def leaf {a : Wire} (w : ℕ) (x : Val (tree w a)) (i : Fin (2 ^ w)) : Val a :=
  (flatten w x)[i.val]'(by rw [length_flatten]; exact i.2)

theorem nodup_iff_leaf {a : Wire} (w : ℕ) (x : Val (tree w a)) :
    (flatten w x).Nodup ↔ Function.Injective (leaf w x) := by
  rw [List.nodup_iff_injective_get]
  constructor
  · intro h i j hij
    have := h (a₁ := ⟨i.val, by rw [length_flatten]; exact i.2⟩)
      (a₂ := ⟨j.val, by rw [length_flatten]; exact j.2⟩) hij
    exact Fin.ext (by simpa using this)
  · intro h u v huv
    have hu := u.2
    have hv := v.2
    rw [length_flatten] at hu hv
    have := @h ⟨u.val, hu⟩ ⟨v.val, hv⟩ huv
    exact Fin.ext (by simpa using this)

theorem leaf_succ_inl {a : Wire} (w : ℕ) (x : Val (tree (w + 1) a)) (j : Fin (2 ^ w))
    (h : j.val < 2 ^ (w + 1)) : leaf (w + 1) x ⟨j.val, h⟩ = leaf w x.1 j := by
  simp only [leaf, flatten]
  rw [List.getElem_append_left]

theorem leaf_succ_inr {a : Wire} (w : ℕ) (x : Val (tree (w + 1) a)) (j : Fin (2 ^ w))
    (h : 2 ^ w + j.val < 2 ^ (w + 1)) : leaf (w + 1) x ⟨2 ^ w + j.val, h⟩ = leaf w x.2 j := by
  simp only [leaf, flatten]
  rw [List.getElem_append_right]
  · simp [length_flatten]
  · rw [length_flatten]; omega

theorem tree_equiv (a : Wire) : ∀ w : ℕ, ∃ e : slots (tree w a) ≃ Fin (2 ^ w) × slots a,
    ∀ (x : Val (tree w a)) i s, bits (tree w a) x (e.symm (i, s)) = bits a (leaf w x i) s
  | 0, => by
    refine ⟨⟨fun s => (⟨0, by simp⟩, s), fun p => p.2, fun _ => rfl, ?_⟩, ?_⟩
    · rintro ⟨i, s⟩
      have : i = ⟨0, by simp⟩ := Fin.ext (by have := i.2; simp at this; omega)
      simp [this]
    · intro x i s
      rfl
  | w + 1 => by
    obtain ⟨e, he⟩ := tree_equiv a w
    sorry

end Ext
