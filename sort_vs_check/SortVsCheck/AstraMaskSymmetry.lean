module

public import SortVsCheck.AstraMaskLiteral

/-! # A key-permutation-invariant AND partner on the all-zero-top slice -/

@[expose] public section

namespace SortVsCheck
open scoped Classical

/-- Permute whole input keys, with destination `i` reading source `π i`. -/
def reindexMaskKeys {n w : ℕ} (π : Equiv.Perm (Fin n)) (z : Fin (n * w) → Bool) :
    Fin (n * w) → Bool :=
  ofKeys fun i => key z (π i)

@[simp] theorem key_reindexMaskKeys {n w : ℕ} (π : Equiv.Perm (Fin n))
    (z : Fin (n * w) → Bool) (i : Fin n) :
    key (reindexMaskKeys π z) i = key z (π i) := by
  funext l
  simp [key, reindexMaskKeys]

private theorem lastTop_swap_smaller_enables {w : ℕ}
    {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort (n := 3) (w := w + 2) F) (k : Fin 3) (h : BF (3 * (w + 2)))
    (hI : IndepOf (pos k 0) h) (α β γ : Bool)
    (hg : ∀ l, Mask.Thru (pos k 0)
      (fun z => xor γ (xor α (z (pos k 0)) && xor β (h z))) (maxLowResidual F k l))
    (z : Fin (3 * (w + 2)) → Bool) (hz : ∀ a : Fin 3, z (pos a 0) = false)
    {i j : Fin 3} (hlt : val (key z i) < val (key z j)) :
    xor β (h (reindexMaskKeys (Equiv.swap k i) z)) = true := by
  let π : Equiv.Perm (Fin 3) := Equiv.swap k i
  let x := reindexMaskKeys π z
  have hi : π k = i := Equiv.swap_apply_left _ _
  have htop (a : Fin 3) : x (pos a 0) = false := by
    change key (reindexMaskKeys π z) a 0 = false
    rw [key_reindexMaskKeys]
    exact hz (π a)
  have hzero : zero (∅ : Finset (Fin 3)) x = x := by
    funext p
    obtain ⟨a, b, rfl⟩ := pos_surjective p
    by_cases hb : b = 0
    · subst b
      simp [htop]
    · simp [hb]
  have hsmaller : val (key x k) < val (key x (π.symm j)) := by
    change val (key (reindexMaskKeys π z) k) < val (key (reindexMaskKeys π z) (π.symm j))
    rwa [key_reindexMaskKeys, key_reindexMaskKeys, hi, π.apply_symm_apply]
  exact lastTop_and_partner_enabled hF k h hI α β γ hg x
    (by rw [hzero]; exact ⟨π.symm j, hsmaller⟩)

/-- Under the explicit invariance assumption on the signed partner, disabling
a final-top AND mask on the all-zero-top slice forces all low keys to agree. -/
theorem lastTop_invariant_and_partner_disabled_eq {w : ℕ}
    {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort (n := 3) (w := w + 2) F) (k : Fin 3) (h : BF (3 * (w + 2)))
    (hI : IndepOf (pos k 0) h) (α β γ : Bool)
    (hg : ∀ l, Mask.Thru (pos k 0)
      (fun z => xor γ (xor α (z (pos k 0)) && xor β (h z))) (maxLowResidual F k l))
    (hInv : ∀ (π : Equiv.Perm (Fin 3)) (z : Fin (3 * (w + 2)) → Bool),
      (∀ i : Fin 3, z (pos i 0) = false) →
      xor β (h (reindexMaskKeys π z)) = xor β (h z))
    (z : Fin (3 * (w + 2)) → Bool) (hz : ∀ i : Fin 3, z (pos i 0) = false)
    (hDisabled : xor β (h z) = false) :
    ∀ i j : Fin 3, key z i = key z j := by
  have hno (i j : Fin 3) : ¬val (key z i) < val (key z j) := by
    intro hlt
    have henabled := lastTop_swap_smaller_enables hF k h hI α β γ hg z hz hlt
    have hinv := hInv (Equiv.swap k i) z hz
    rw [hDisabled, henabled] at hinv
    contradiction
  intro i j
  exact val_injective (by have h₁ := hno i j; have h₂ := hno j i; omega)

/-- Either a disabled zero-top row has an enabling swap that puts a
strictly smaller key in the singled position, or every disabled zero-top row
has equal keys and is enabled by each individual low-bit flip. -/
theorem lastTop_and_partner_disabled_dichotomy {w : ℕ}
    {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort (n := 3) (w := w + 2) F) (k : Fin 3) (h : BF (3 * (w + 2)))
    (hI : IndepOf (pos k 0) h) (α β γ : Bool)
    (hg : ∀ l, Mask.Thru (pos k 0)
      (fun z => xor γ (xor α (z (pos k 0)) && xor β (h z))) (maxLowResidual F k l)) :
    (∃ (z : Fin (3 * (w + 2)) → Bool) (i j : Fin 3),
      (∀ a : Fin 3, z (pos a 0) = false) ∧ xor β (h z) = false ∧
      val (key z i) < val (key z j) ∧
      xor β (h (reindexMaskKeys (Equiv.swap k i) z)) = true) ∨
    (∀ z : Fin (3 * (w + 2)) → Bool, (∀ a : Fin 3, z (pos a 0) = false) →
      xor β (h z) = false →
      (∀ i j : Fin 3, key z i = key z j) ∧
      ∀ (i : Fin 3) (l : Fin (w + 1)),
        xor β (h (upd (pos i l.succ) (!(z (pos i l.succ))) z)) = true) := by
  by_cases hWitness : ∃ (z : Fin (3 * (w + 2)) → Bool) (i j : Fin 3),
      (∀ a : Fin 3, z (pos a 0) = false) ∧ xor β (h z) = false ∧
      val (key z i) < val (key z j) ∧
      xor β (h (reindexMaskKeys (Equiv.swap k i) z)) = true
  · exact Or.inl hWitness
  have hequal (z : Fin (3 * (w + 2)) → Bool) (hz : ∀ a : Fin 3, z (pos a 0) = false)
      (hd : xor β (h z) = false) (i j : Fin 3) : key z i = key z j := by
    have hno (a b : Fin 3) : ¬val (key z a) < val (key z b) :=
      fun hlt => hWitness ⟨z, a, b, hz, hd, hlt,
        lastTop_swap_smaller_enables hF k h hI α β γ hg z hz hlt⟩
    exact val_injective (by have h₁ := hno i j; have h₂ := hno j i; omega)
  refine Or.inr (fun z hz hd => ⟨hequal z hz hd, fun i l => ?_⟩)
  let z' := upd (pos i l.succ) (!(z (pos i l.succ))) z
  have htop (a : Fin 3) : z' (pos a 0) = false := by
    have hne : pos a 0 ≠ pos i l.succ := fun e => Fin.succ_ne_zero l (pos_injective e).2.symm
    exact (upd_ne hne _ _).trans (hz a)
  change xor β (h z') = true
  cases hDisabled : xor β (h z') with
  | true => rfl
  | false =>
    have hother : ∀ i : Fin 3, ∃ j : Fin 3, j ≠ i := by decide
    obtain ⟨j, hj⟩ := hother i
    have hne : pos j l.succ ≠ pos i l.succ := fun e => hj (pos_injective e).1
    have he := congrFun (hequal z' htop hDisabled i j) l.succ
    have he' := congrFun (hequal z hz hd i j) l.succ
    change z' (pos i l.succ) = z' (pos j l.succ) at he
    change z (pos i l.succ) = z (pos j l.succ) at he'
    dsimp only [z'] at he
    rw [upd_same, upd_ne hne, ← he'] at he
    have hbad : ∀ b : Bool, (!b) ≠ b := by decide
    exact (hbad _ he).elim

end SortVsCheck
