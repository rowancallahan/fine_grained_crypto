module

public import SortVsCheck.AverageCase

@[expose] public section

namespace SortVsCheck

open Cslib.Circuits

theorem sortsAt_id_iff {σ : Signature} (I : Interpretation σ Bool) {n w : ℕ}
    (x : Fin (n * w) → Bool) :
    SortsAt I (Circuit.id σ (n * w)) x ↔ SortedKeys x := by
  unfold SortsAt
  have he : (Circuit.id σ (n * w)).eval I x = x := by funext i; simp [Circuit.eval]
  rw [he]
  exact ⟨fun h => h.2, fun h => ⟨⟨Equiv.refl _, fun i => rfl⟩, h⟩⟩

theorem sortedKeys_one_mono_iff {n : ℕ} (x : Fin (n * 1) → Bool) :
    SortedKeys x ↔ ∀ i j : Fin n, i ≤ j → (x (pos i 0)).toNat ≤ (x (pos j 0)).toNat := by
  unfold SortedKeys key
  simp [val]

theorem sortedKeys_one_mono_iff' {n : ℕ} (x : Fin (n * 1) → Bool) :
    SortedKeys x ↔ ∀ k l : Fin (n * 1), k ≤ l → (x k).toNat ≤ (x l).toNat := by
  rw [sortedKeys_one_mono_iff]
  have e : ∀ k : Fin (n * 1), ∃ i : Fin n, pos i 0 = k := fun k =>
    ⟨⟨k.val, by have := k.isLt; omega⟩, Fin.ext (by simp [pos])⟩
  constructor
  · intro h k l hkl
    obtain ⟨i, rfl⟩ := e k
    obtain ⟨j, rfl⟩ := e l
    apply h i j
    have : (pos i 0).val ≤ (pos j 0).val := hkl
    simpa [pos] using this
  · intro h i j hij
    apply h
    show (pos i 0).val ≤ (pos j 0).val
    have : (i : ℕ) ≤ j := hij
    simpa [pos] using this

theorem card_sorted_one (n : ℕ) :
    (Finset.univ.filter fun x : Fin (n * 1) → Bool => SortedKeys x).card = n + 1 := by
  classical
  let g : Fin (n + 1) → (Fin (n * 1) → Bool) := fun a k => decide (a.val ≤ k.val)
  have hinj : Function.Injective g := by
    have key : ∀ a b : Fin (n + 1), a.val < b.val → g a ≠ g b := by
      intro a b hab h
      have hb := b.isLt
      have := congrFun h ⟨a.val, by omega⟩
      simp [g] at this
      omega
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact key a b h hab
    · exact key b a h hab.symm
  have himg : (Finset.univ.filter fun x : Fin (n * 1) → Bool => SortedKeys x)
      = Finset.univ.image g := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hx
      rw [sortedKeys_one_mono_iff'] at hx
      by_cases h : ∃ k, x k = true
      · have hne : (Finset.univ.filter fun k => x k = true).Nonempty := by
          obtain ⟨k, hk⟩ := h; exact ⟨k, by simp [hk]⟩
        let k0 := (Finset.univ.filter fun k => x k = true).min' hne
        have hk0 : x k0 = true := by
          have := Finset.min'_mem _ hne
          simpa using this
        refine ⟨⟨k0.val, by have := k0.isLt; omega⟩, ?_⟩
        funext k
        simp only [g]
        cases hxk : x k
        · simp only [decide_eq_false_iff_not, not_le]
          by_contra hc
          push Not at hc
          have := hx k0 k (Fin.le_def.mpr hc)
          rw [hk0, hxk] at this
          simp at this
        · have : k0 ≤ k := Finset.min'_le _ _ (by simp [hxk])
          simp [Fin.le_def.mp this]
      · push Not at h
        refine ⟨⟨n, by omega⟩, ?_⟩
        funext k
        have := k.isLt
        simp [g, h k]
        omega
    · rintro ⟨a, rfl⟩
      rw [sortedKeys_one_mono_iff']
      intro k l hkl
      have hkl' : k.val ≤ l.val := hkl
      by_cases hk : a.val ≤ k.val <;> by_cases hl : a.val ≤ l.val <;>
        first | omega | simp [g, hk, hl]
  rw [himg, Finset.card_image_of_injective _ hinj]
  simp

theorem sortsExceptFraction_id_iff {σ : Signature} (I : Interpretation σ Bool) (n : ℕ) (ε : ℚ) :
    SortsExceptFraction I (Circuit.id σ (n * 1)) ε ↔ (1 - ε) * 2 ^ n ≤ (n : ℚ) + 1 := by
  unfold SortsExceptFraction
  have : (Finset.univ.filter fun x => SortsAt I (Circuit.id σ (n * 1)) x)
      = Finset.univ.filter fun x : Fin (n * 1) → Bool => SortedKeys x := by
    ext x; simp [sortsAt_id_iff]
  rw [this, card_sorted_one, Nat.mul_one]
  push_cast
  rfl

theorem not_sortsExceptFraction_id_half {σ : Signature} (I : Interpretation σ Bool) {n : ℕ}
    (hn : 4 ≤ n) : ¬ SortsExceptFraction I (Circuit.id σ (n * 1)) (1 / 2) := by
  rw [sortsExceptFraction_id_iff]
  have h : 2 * n + 2 < 2 ^ n := by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ m hm ih => rw [pow_succ]; omega
  have h' : (2 * n + 2 : ℚ) < 2 ^ n := by exact_mod_cast h
  intro hle
  linarith

end SortVsCheck
