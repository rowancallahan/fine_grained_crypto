import OAI.LinearAlgebra.MatrixExponent.Diagram.Permute

namespace Ext
open OAI.LinearAlgebra.MatrixExponent
open scoped Classical

theorem bits_pair_inl (a b : Wire) (x : Val (.pair a b)) (i : slots a) :
    bits (.pair a b) x (Sum.inl i) = bits a x.1 i := rfl
theorem bits_pair_inr (a b : Wire) (x : Val (.pair a b)) (i : slots b) :
    bits (.pair a b) x (Sum.inr i) = bits b x.2 i := rfl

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
    have hu : u.val < 2 ^ w := lt_of_lt_of_eq u.2 (length_flatten w x)
    have hv : v.val < 2 ^ w := lt_of_lt_of_eq v.2 (length_flatten w x)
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
  | 0 => by
    refine ⟨⟨fun s => (⟨0, by simp⟩, s), fun p => p.2, fun _ => rfl, ?_⟩, ?_⟩
    · rintro ⟨i, s⟩
      have : i = ⟨0, by simp⟩ := Fin.ext (by have := i.2; simp at this; omega)
      simp [this]
    · intro x i s
      have : leaf 0 x i = x := by simp [leaf, flatten]
      rw [this]
      rfl
  | w + 1 => by
    obtain ⟨e, he⟩ := tree_equiv a w
    have hc : 2 ^ w + 2 ^ w = 2 ^ (w + 1) := by rw [pow_succ]; ring
    let g : Fin (2 ^ w) ⊕ Fin (2 ^ w) ≃ Fin (2 ^ (w + 1)) := finSumFinEquiv.trans (finCongr hc)
    let e' : slots (tree (w + 1) a) ≃ Fin (2 ^ (w + 1)) × slots a :=
      (e.sumCongr e).trans ((Equiv.sumProdDistrib _ _ _).symm.trans (g.prodCongr (Equiv.refl _)))
    refine ⟨e', ?_⟩
    intro x i s
    obtain ⟨q, rfl⟩ := g.surjective i
    rcases q with j | j
    · have h1 : e'.symm (g (Sum.inl j), s) = Sum.inl (e.symm (j, s)) := by
        rw [Equiv.symm_apply_eq]; simp [e']
      have h2 : g (Sum.inl j) = ⟨j.val, by omega⟩ := Fin.ext (by simp [g])
      rw [h1, bits_pair_inl, he, h2, leaf_succ_inl]
    · have h1 : e'.symm (g (Sum.inr j), s) = Sum.inr (e.symm (j, s)) := by
        rw [Equiv.symm_apply_eq]; simp [e']
      have h2 : g (Sum.inr j) = ⟨2 ^ w + j.val, by omega⟩ := Fin.ext (by simp [g]; omega)
      rw [h1, bits_pair_inr, he, h2, leaf_succ_inr]

/-- Position of bit `j` of key `i`: `i * w + j` (as in `SortVsCheck.pos`). -/
def posE {n w : ℕ} (i : Fin n) (j : Fin w) : Fin (n * w) :=
  ⟨i * w + j, by
    have hi : (i : ℕ) + 1 ≤ n := i.isLt
    have hj : (j : ℕ) < w := j.isLt
    calc (i : ℕ) * w + j < i * w + w := by omega
      _ = (i + 1) * w := (Nat.succ_mul _ _).symm
      _ ≤ n * w := Nat.mul_le_mul_right w hi⟩

def keyE {n w : ℕ} (x : Fin (n * w) → Bool) (i : Fin n) : Fin w → Bool := fun j => x (posE i j)

/-- The `n` keys of `x` are pairwise different (as in `SortVsCheck.AllDistinct`). -/
def AllDistinctE {n w : ℕ} (x : Fin (n * w) → Bool) : Prop :=
  ∀ i j : Fin n, i ≠ j → keyE x i ≠ keyE x j

theorem wd_word (n : ℕ) : wd (word n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [wd, ih, add_comm]

theorem enc (w : ℕ) : ∃ τ : Fin (2 ^ w * (2 * w)) ≃ slots (lists w 1),
    ∀ x : Val (lists w 1), (flatten w x.1).Nodup ↔
      AllDistinctE (fun p => bits (lists w 1) x (τ p)) := by
  obtain ⟨e, he⟩ := tree_equiv (word (2 * w)) w
  let ω : slots (word (2 * w)) ≃ Fin (2 * w) :=
    Fintype.equivOfCardEq (by simp [card_slots, wd_word])
  let τ : Fin (2 ^ w * (2 * w)) ≃ slots (lists w 1) :=
    (finProdFinEquiv.symm.trans (((Equiv.refl _).prodCongr ω.symm).trans e.symm)).trans
      (Equiv.sumEmpty _ Empty).symm
  refine ⟨τ, fun x => ?_⟩
  have hk : ∀ (i : Fin (2 ^ w)) (j : Fin (2 * w)),
      bits (lists w 1) x (τ (posE i j)) = bits (word (2 * w)) (leaf w x.1 i) (ω.symm j) := by
    intro i j
    have : finProdFinEquiv.symm (posE i j) = (i, j) := by
      rw [Equiv.symm_apply_eq]
      apply Fin.ext
      simp [posE, finProdFinEquiv]
      ring
    have h2 : τ (posE i j) = Sum.inl (e.symm (i, ω.symm j)) := by
      simp [τ, this]
    rw [h2, bits_pair_inl, he]
  have hkE : ∀ i : Fin (2 ^ w), keyE (fun p => bits (lists w 1) x (τ p)) i =
      fun j => bits (word (2 * w)) (leaf w x.1 i) (ω.symm j) := fun i => funext fun j => hk i j
  have hkey : ∀ i i' : Fin (2 ^ w),
      keyE (fun p => bits (lists w 1) x (τ p)) i = keyE (fun p => bits (lists w 1) x (τ p)) i' ↔
        leaf w x.1 i = leaf w x.1 i' := by
    intro i i'
    rw [hkE, hkE]
    constructor
    · intro h
      apply (bits (word (2 * w))).injective
      funext s
      have := congrFun h (ω s)
      simpa using this
    · intro h
      rw [h]
  rw [nodup_iff_leaf]
  unfold AllDistinctE
  constructor
  · intro hinj i i' hne hkeq
    exact hne (hinj ((hkey i i').1 hkeq))
  · intro h i i' hl
    by_contra hne
    exact h i i' hne ((hkey i i').2 hl)

end Ext
