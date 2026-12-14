module

public import SortVsCheck.ManyKey

/-!
# Lifting lemmas for the class-counting framework

`SortLB n w B` : every straight-line family containing all outputs of a sorter of `n` keys of
`w` bits has at least `B` non-trivial classes.

* `SortLB.bit`  : `SortLB n (w+1) B → SortLB n (w+2) (B + 2n)`  (for `2 ≤ n`).
* `SortLB.key`  : `SortLB n w B → SortLB (n+1) w (B + w)`        (for `1 ≤ n`).
* circuit corollaries `SortLB.circuit`, `SortLB.circuit_B2`.
-/

@[expose] public section

namespace SortVsCheck

open Cslib.Circuits

open scoped Classical

/-- Class-counting lower bound `B` for sorting `n` keys of `w` bits. -/
def SortLB (n w B : ℕ) : Prop :=
  ∀ (S : Finset (BF (n * w))) (F : (Fin (n * w) → Bool) → Fin (n * w) → Bool),
    IsSort F → SL S → (∀ p, IsWire S (fun z => F z p)) → B ≤ N S

/-! ### Bit lifting -/

theorem SortLB.bit {n w B : ℕ} (hn : 2 ≤ n) (h : SortLB n (w + 1) B) :
    SortLB n (w + 2) (B + 2 * n) := by
  intro S F hF hS hW
  have hl := layer hn hF hS hW
  have := h (S.image (precomp (emb0n n (w + 1)))) (lowSort F) hF.lowSort
    (sl_cmp _ (emb0n_atom n (w + 1)) hS) (by
      intro p
      obtain ⟨i, j, rfl⟩ := pos_surjective p
      rw [lowSort_pos]
      exact isWire_cmp _ (emb0n_atom n (w + 1)) (hW _))
  omega

/-! ### Circuit corollaries -/

universe v

theorem SortLB.circuit {n w B : ℕ} (h : SortLB n w B) {σ : Signature.{v}}
    (I : Interpretation σ Bool) (C : Circuit σ (n * w) (n * w)) (hC : C.FanInAtMost 2)
    (hs : Sorts I C) : B ≤ C.size := by
  have hb := h (gateSet C.program I) (C.eval I) hs
    (sl_gateSet C.program I hC) (fun p => isWire_wireFunction _ _ _)
  have hc : (gateSet C.program I).card ≤ C.size := by
    simpa [gateSet] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin C.size)))
      (f := fun j => C.program.gateFunction I j))
  exact hb.trans ((N_le_card _).trans hc)

theorem SortLB.circuit_B2 {n w B : ℕ} (h : SortLB n w B)
    (C : Circuit (fullSignature 2 Bool) (n * w) (n * w)) (hs : Sorts B2 C) : B ≤ C.size :=
  h.circuit B2 C (fanInAtMost_two_full C.program) hs

/-! ### Outputs of a sorting function are distinct non-trivial classes -/

theorem IsSort.const_keys {m w : ℕ} {F : (Fin (m * w) → Bool) → Fin (m * w) → Bool}
    (hF : IsSort F) (b : Fin m → Bool) (i : Fin m) (j : Fin w) :
    F (ofKeys fun t _ => b t) (pos i j) = true ↔
      (Finset.univ.filter fun t : Fin m => b t = false).card ≤ i :=
  sorted_const_keys b (hF _).1 (hF _).2 i j

theorem IsSort.not_triv {m w : ℕ} (hm : 2 ≤ m)
    {F : (Fin (m * w) → Bool) → Fin (m * w) → Bool} (hF : IsSort F) (p : Fin (m * w)) :
    ¬Triv (fun z => F z p) := by
  obtain ⟨i, j, rfl⟩ := pos_surjective p
  have k1 := hF.const_keys (fun _ => true) i j
  simp at k1
  rintro (⟨b, hb⟩ | ⟨q, b, hb⟩)
  · have k2 := hF.const_keys (fun _ => false) i j
    simp at k2
    have e1 := congrFun hb (ofKeys fun t _ => (true : Bool))
    have e2 := congrFun hb (ofKeys fun t _ => (false : Bool))
    rw [k1] at e1
    have := k2.1 (e2.trans e1.symm)
    have := i.isLt
    omega
  · obtain ⟨i0, j0, rfl⟩ := pos_surjective q
    have e1 := congrFun hb (ofKeys fun t _ => (true : Bool))
    have e2 := congrFun hb (ofKeys fun t _ => decide (t ≠ i0))
    have e3 := congrFun hb (ofKeys fun t _ => decide (t = i0))
    simp only [ofKeys_pos] at e1 e2 e3
    have h2 := hF.const_keys (fun t => decide (t ≠ i0)) i j
    have h3 := hF.const_keys (fun t => decide (t = i0)) i j
    rw [k1] at e1
    cases b
    · simp [Finset.filter_eq', Finset.filter_ne'] at e2 e3 h2 h3
      rw [e2] at h2
      rw [e3] at h3
      simp at h2 h3
      omega
    · simp at e1

theorem IsSort.norm_ne {m w : ℕ} (hm : 2 ≤ m)
    {F : (Fin (m * w) → Bool) → Fin (m * w) → Bool} (hF : IsSort F) {p q : Fin (m * w)}
    (hpq : p ≠ q) : norm (fun z => F z p) ≠ norm (fun z => F z q) := by
  intro h
  obtain ⟨i, j, rfl⟩ := pos_surjective p
  obtain ⟨i', j', rfl⟩ := pos_surjective q
  have k1 := hF.const_keys (fun _ => true) i j
  have k1' := hF.const_keys (fun _ => true) i' j'
  simp at k1 k1'
  rcases norm_eq_cases h with he | he
  · have he : ∀ x, F x (pos i j) = F x (pos i' j') := fun x => congrFun he x
    have key : ∀ b : Fin m → Bool,
        (Finset.univ.filter fun t : Fin m => b t = false).card ≤ i ↔
          (Finset.univ.filter fun t : Fin m => b t = false).card ≤ i' := fun b => by
      rw [← hF.const_keys b i j, ← hF.const_keys b i' j', he]
    have hIic : ∀ a : Fin m, (Finset.univ.filter fun t : Fin m => decide (a < t) = false).card
        = a + 1 := fun a => by
      rw [← Fin.card_Iic]; congr 1; ext t; simp
    have h1 := key fun t => decide (i < t)
    have h2 := key fun t => decide (i' < t)
    rw [hIic] at h1 h2
    have hi : i = i' := Fin.ext (by omega)
    subst hi
    have h3 := he (ofKeys fun _ t => decide (t = j))
    rw [sorted_same_keys _ (hF _).1, sorted_same_keys _ (hF _).1] at h3
    have hj : j' = j := by simpa using h3
    exact hpq (by rw [hj])
  · have := congrFun he (ofKeys fun _ _ => (true : Bool))
    simp only [k1, k1'] at this
    simp at this

/-! ### Key lifting -/

/-- Keys of the embedding: a zero key in front of the keys of `z`. -/
def ekey (n w : ℕ) (z : Fin (n * w) → Bool) : Fin (n + 1) → Fin w → Bool :=
  Fin.cons (α := fun _ => Fin w → Bool) (fun _ => false) (fun i => key z i)

/-- Prepend a zero key. -/
def emb0k (n w : ℕ) (z : Fin (n * w) → Bool) : Fin ((n + 1) * w) → Bool :=
  ofKeys (ekey n w z)

@[simp] theorem emb0k_zero (n w : ℕ) (z : Fin (n * w) → Bool) (j : Fin w) :
    emb0k n w z (pos 0 j) = false := by
  simp [emb0k, ekey]

@[simp] theorem emb0k_succ (n w : ℕ) (z : Fin (n * w) → Bool) (i : Fin n) (j : Fin w) :
    emb0k n w z (pos i.succ j) = z (pos i j) := by
  simp [emb0k, ekey, key]

theorem emb0k_atom (n w : ℕ) (p : Fin ((n + 1) * w)) : Atom (fun z => emb0k n w z p) := by
  obtain ⟨i, j, rfl⟩ := pos_surjective p
  cases i using Fin.cases with
  | zero => exact Or.inl ⟨false, by funext z; simp⟩
  | succ i => exact Or.inr ⟨pos i j, by funext z; simp⟩

theorem key_emb0k_succ (n w : ℕ) (z : Fin (n * w) → Bool) (i : Fin n) :
    key (emb0k n w z) i.succ = key z i := by
  funext j; simp [key]

theorem key_emb0k_zero (n w : ℕ) (z : Fin (n * w) → Bool) :
    key (emb0k n w z) 0 = fun _ => false := by
  funext j; simp [key]

/-- The sorter of the last `n` keys obtained by fixing the first key to zero. -/
def dropSort {n w : ℕ} (F : (Fin ((n + 1) * w) → Bool) → Fin ((n + 1) * w) → Bool)
    (z : Fin (n * w) → Bool) : Fin (n * w) → Bool :=
  ofKeys fun i j => F (emb0k n w z) (pos i.succ j)

theorem dropSort_pos {n w : ℕ} (F : (Fin ((n + 1) * w) → Bool) → Fin ((n + 1) * w) → Bool)
    (i : Fin n) (j : Fin w) :
    (fun z => dropSort F z (pos i j)) = precomp (emb0k n w) (fun z => F z (pos i.succ j)) := by
  funext z
  simp [dropSort, precomp]

theorem IsSort.key_zero {n w : ℕ} {F : (Fin ((n + 1) * w) → Bool) → Fin ((n + 1) * w) → Bool}
    (hF : IsSort F) (z : Fin (n * w) → Bool) :
    key (F (emb0k n w z)) 0 = fun _ => false := by
  obtain ⟨π, hπ⟩ := (hF (emb0k n w z)).1
  obtain ⟨a, ha⟩ := π.surjective 0
  have h1 := (hF (emb0k n w z)).2 0 a (Fin.zero_le _)
  rw [hπ a, ha, key_emb0k_zero, val_const_false] at h1
  apply val_injective
  rw [val_const_false]
  omega

theorem IsSort.drop {n w : ℕ}
    {F : (Fin ((n + 1) * w) → Bool) → Fin ((n + 1) * w) → Bool} (hF : IsSort F) :
    IsSort (SortVsCheck.dropSort F) := by
  intro z
  have hk0 := hF.key_zero z
  obtain ⟨π, hπ⟩ := (hF (emb0k n w z)).1
  obtain ⟨a, ha⟩ := π.surjective 0
  set π' : Equiv.Perm (Fin (n + 1)) := (Equiv.swap 0 a).trans π with hπ'
  have hπ'0 : π' 0 = 0 := by simp [hπ', ha]
  have hk : ∀ i, key (F (emb0k n w z)) i = key (emb0k n w z) (π' i) := by
    intro i
    by_cases h0 : i = 0
    · subst h0; rw [hπ'0, hk0, key_emb0k_zero]
    by_cases hia : i = a
    · subst hia
      have : π' i = π 0 := by simp [hπ']
      rw [this, ← hπ, hk0, hπ i, ha, key_emb0k_zero]
    · have : π' i = π i := by simp [hπ', Equiv.swap_apply_of_ne_of_ne h0 hia]
      rw [this, hπ]
  have hne : ∀ i : Fin n, π' i.succ ≠ 0 := fun i h =>
    absurd (π'.injective (h.trans hπ'0.symm)) (Fin.succ_ne_zero i)
  let σf : Fin n → Fin n := fun i => (π' i.succ).pred (hne i)
  have hσ : ∀ i, (σf i).succ = π' i.succ := fun i => Fin.succ_pred _ _
  have hinj : Function.Injective σf := fun i i' h => by
    have := congrArg Fin.succ h
    rw [hσ, hσ] at this
    exact Fin.succ_injective _ (π'.injective this)
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective σf (Finite.injective_iff_bijective.1 hinj)
  have hkey : ∀ i, key (dropSort F z) i = key (F (emb0k n w z)) i.succ := by
    intro i; funext j; simp [key, SortVsCheck.dropSort]
  refine ⟨⟨σ, fun i => ?_⟩, fun i j hij => ?_⟩
  · rw [hkey, hk, ← hσ, key_emb0k_succ]
    rfl
  · rw [hkey, hkey]
    exact (hF (emb0k n w z)).2 _ _ (Fin.succ_le_succ_iff.2 hij)

theorem SortLB.key {n w B : ℕ} (hn : 1 ≤ n) (h : SortLB n w B) :
    SortLB (n + 1) w (B + w) := by
  intro S F hF hS hW
  have hm : 2 ≤ n + 1 := by omega
  set f : Fin w → BF ((n + 1) * w) := fun j z => F z (pos 0 j) with hf
  have hfS : ∀ j, f j ∈ S := fun j =>
    (hW (pos 0 j)).resolve_left fun hA => hF.not_triv hm _ (atom_triv hA)
  let K : Finset (BF ((n + 1) * w)) := Finset.univ.image fun j => norm (f j)
  have hKinj : Function.Injective fun j => norm (f j) := fun j j' hjj => by
    by_contra hne
    exact hF.norm_ne hm (p := pos 0 j) (q := pos 0 j')
      (fun he => hne (pos_injective he).2) hjj
  have hKc : K.card = w := by
    rw [Finset.card_image_of_injective _ hKinj]; simp
  have hdrop := drop_set (emb0k n w) (emb0k_atom n w) (S := S) K
    (by
      intro k hk
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hk
      exact ⟨f j, hfS j, hF.not_triv hm _, rfl⟩)
    (by
      intro g hg hgK
      left
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hgK
      have hz : Triv (precomp (emb0k n w) (f j)) := by
        refine Or.inl ⟨false, ?_⟩
        funext z
        have := congrFun (hF.key_zero z) j
        exact this
      exact (triv_congr (cmp_congr (emb0k n w) hj)).1 hz)
  have hB := h (S.image (precomp (emb0k n w))) (dropSort F) hF.drop
    (sl_cmp _ (emb0k_atom n w) hS) (by
      intro p
      obtain ⟨i, j, rfl⟩ := pos_surjective p
      rw [dropSort_pos]
      exact isWire_cmp _ (emb0k_atom n w) (hW _))
  omega

end SortVsCheck
