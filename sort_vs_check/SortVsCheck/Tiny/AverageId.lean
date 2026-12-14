module

public import SortVsCheck.AverageCase

@[expose] public section

namespace SortVsCheck

open Cslib.Circuits

theorem sortsAt_id_iff {σ : Signature} (I : Interpretation σ Bool) {n w : ℕ}
    (x : Fin (n * w) → Bool) :
    SortsAt I (Circuit.id σ (n * w)) x ↔ SortedKeys x := by
  unfold SortsAt
  simp only [Circuit.eval_id]
  exact ⟨fun h => h.2, fun h => ⟨⟨Equiv.refl _, fun i => rfl⟩, h⟩⟩

theorem sortedKeys_one_iff {n : ℕ} (x : Fin (n * 1) → Bool) :
    SortedKeys x ↔ ∀ i j : Fin n, i ≤ j → (x (pos i 0)).toNat ≤ (x (pos j 0)).toNat := by
  unfold SortedKeys key
  simp [val]

end SortVsCheck
