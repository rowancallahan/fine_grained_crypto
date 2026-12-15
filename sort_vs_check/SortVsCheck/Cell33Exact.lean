module

public import SortVsCheck.Cell33ThinMaskS
public import SortVsCheck.Cell33Theta

/-! # Task 1 at the first width where the linear bound could fail

The seven-class step leaves only one possible size below the target. Keeping the
previous width's bound also rules out every eight-class peel, regardless of how
the smaller sorter is obtained.
-/

@[expose] public section

namespace SortVsCheck

def ExactMaskP (w : ℕ) (S : Finset (BF (3 * (w + 2)))) : Prop :=
  NoKill4 S ∧ 2 ≤ w ∧ N S = 8 * (w + 2) - 5 ∧
    SortFamBound 3 (w + 1) (8 * (w + 1) - 4)

theorem exactMaskP_dual {w : ℕ} (S : Finset (BF (3 * (w + 2)))) (h : ExactMaskP w S) :
    ExactMaskP w (S.image dual) :=
  ⟨noKill4_dual h.1, h.2.1, (N_dual S).trans h.2.2.1, h.2.2.2⟩

theorem ExactMaskP.noPeel {w : ℕ} {S : Finset (BF (3 * (w + 2)))} (h : ExactMaskP w S) :
    ¬Peel 3 w 8 S := by
  obtain ⟨_, _, hs, hB⟩ := h
  rintro ⟨T, G, hG, hT, hW, hN⟩
  have := hB T G hG hT hW
  omega

/-- A maximum loss of three at zero forces exactly four more losses on
the two remaining tops. Thus an eighth loss must come from another argument. -/
theorem ExactMaskP.zeroLoss {w : ℕ} {S : Finset (BF (3 * (w + 2)))} (h : ExactMaskP w S)
    {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort F) (hS : SL S) (hW : ∀ p, IsWire S (fun z => F z p)) (i : Fin 3)
    (hk : N (S.image (precomp (upd (pos i 0) false))) + 3 ≤ N S) :
    N (S.image (precomp (zero (∅ : Finset (Fin 3))))) + 7 = N S := by
  obtain ⟨a, b, hab, hR⟩ := Finset.card_eq_two.1
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] :
      (Finset.univ.erase i).card = 2)
  have hb := base_two (by omega) hF hS hW hab
  rw [zero_pair_eq S hR] at hb
  by_contra hne
  exact h.noPeel (peel_of_zero hF hS hW (by omega))

theorem widthStep3Lin_of_exactMask (H : IsolatedMaskOpenP ExactMaskP) : WidthStep3Lin := by
  intro u hu hB
  by_cases h : u = 2
  · subst u
    exact sortFamBound_three_three
  obtain ⟨w, rfl⟩ : ∃ w, u = w + 1 := ⟨u - 1, by omega⟩
  intro S F hF hS hW
  by_contra hs
  have h7 := widthStep_three_seven (w + 1) _ (by omega) hB S F hF hS hW
  have hn : NoKill4 S := by
    intro i c hk
    obtain ⟨T, G, hG, hT, hV, hN⟩ := claimB8_kill hF hS hW i c hk
    have := hB T G hG hT hV
    omega
  have he : ExactMaskP w S := ⟨hn, by omega, by omega, hB⟩
  apply he.noPeel
  by_cases h3 : ∃ (i : Fin 3) (c : Bool), N (S.image (precomp (upd (pos i 0) c))) + 3 ≤ N S
  · obtain ⟨i, c, hk⟩ := h3
    exact peel_eight_of_threeP (thinMaskedOpen3P_of_cases H) exactMaskP_dual hF hS hW he i c hk
  · exact peel_eight_of_L8 l8Theta hF hS hW fun i c h' => h3 ⟨i, c, h'⟩

/-- No change to the original target. The reverse implication uses the previous
width only during induction, then rules out all undersized families. -/
theorem isolatedMaskSmall_iff_exact : IsolatedMaskSmall ↔ IsolatedMaskOpenP ExactMaskP := by
  constructor
  · intro H w F S hF hS hW i a b hab hia hib hk he
    obtain ⟨hn, hw, hs, _⟩ := he
    exact H w F S hF hS hW i a b hab hia hib hk ⟨hn, by omega, by omega⟩
  · intro H w F S hF hS hW i a b hab hia hib hk hp
    have hB := sortFamBound_three_lin (widthStep3Lin_of_exactMask H) w
    rw [Nat.add_comm 2 w] at hB
    exact False.elim ((Nat.not_le_of_lt hp.2.2) (hB S F hF hS hW))

open scoped Classical

/-- When the loss bound in `drop_set` is tight, no further class can die or
merge with another surviving class. Otherwise insert it into the kill set. -/
theorem drop_set_tight {n m : ℕ} (e : (Fin n → Bool) → (Fin m → Bool))
    (he : ∀ p, Atom (fun y => e y p)) {S : Finset (BF m)} (K : Finset (BF m))
    (hK : ∀ k ∈ K, ∃ f ∈ S, ¬Triv f ∧ norm f = k)
    (hdead : ∀ f ∈ S, norm f ∈ K → Triv (precomp e f) ∨
      ∃ h ∈ S, ¬Triv h ∧ norm h ∉ K ∧ norm (precomp e h) = norm (precomp e f))
    (htight : N (S.image (precomp e)) + K.card = N S)
    {u : BF m} (hu : u ∈ S) (huT : ¬Triv u) (huK : norm u ∉ K) :
    ¬Triv (precomp e u) ∧ ∀ v ∈ S, ¬Triv v → norm v ∉ K →
      norm (precomp e v) = norm (precomp e u) → norm v = norm u := by
  have extra : ¬(Triv (precomp e u) ∨ ∃ v ∈ S, ¬Triv v ∧ norm v ∉ K ∧
      norm v ≠ norm u ∧ norm (precomp e v) = norm (precomp e u)) := by
    intro hx
    have loss := drop_set e he (S := S) (insert (norm u) K) (by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | h
      · exact ⟨u, hu, huT, rfl⟩
      · exact hK k h) (by
      intro f hf hfK
      by_cases heq : norm (precomp e f) = norm (precomp e u)
      · rcases hx with ht | ⟨v, hv, hT, hK', hne, hvu⟩
        · exact Or.inl ((triv_congr heq).2 ht)
        · exact Or.inr ⟨v, hv, hT, by simp [hne, hK'], hvu.trans heq.symm⟩
      rcases Finset.mem_insert.mp hfK with h | h
      · exact False.elim (heq (cmp_congr e h))
      rcases hdead f hf h with ht | ⟨v, hv, hT, hK', hvf⟩
      · exact Or.inl ht
      by_cases hne : norm v = norm u
      · exact False.elim (heq (hvf.symm.trans (cmp_congr e hne)))
      · exact Or.inr ⟨v, hv, hT, by simp [hne, hK'], hvf⟩)
    rw [Finset.card_insert_of_notMem huK] at loss
    omega
  exact ⟨fun h => extra (.inl h), fun v hv ht hk heq => by
    by_contra hne
    exact extra (.inr ⟨v, hv, ht, hk, hne, heq⟩)⟩
end SortVsCheck
