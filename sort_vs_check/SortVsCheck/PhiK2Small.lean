module

public import SortVsCheck.PhiDual

/-!
# The smallest instance of `PhiLemmaK2` is FALSE

`PhiLemmaK2At K n w` is the body of `PhiLemmaK2 K` at fixed `n`, `w`.  We prove
`¬ PhiLemmaK2At 3 2 1` (3 keys, 1 bit, i.e. 3 input bits, requiring rank loss `≥ 1`), hence
`¬ PhiLemmaK2 3` (and `¬ PhiLemmaK2 K` for all `K ≤ 3`).

Counterexample family (all gates are binary operations on earlier wires):
`a01 = x0 ⊕ x1`, `a02 = x0 ⊕ x2`, `gg = a01 ∧ a02`, `mj = gg ⊕ x0` (this is `MAJ3`),
`par = a01 ⊕ x2`, `an = mj ∧ par` (this is `AND3`), `orr = mj ∨ par` (this is `OR3`).
The only non-affine non-output class is `gg`, so `usp ≤ span (1, x0, x1, x2, gg)`; restricting any
one variable to a constant leaves `gg` non-affine, hence the kernel of the restriction has
dimension `1` (just the killed variable) and the rank loss is `0`, on every key and both sides.
-/

@[expose] public section

namespace SortVsCheck

open scoped Classical

/-- The body of `PhiLemmaK2 K` at fixed `n` and `w`. -/
def PhiLemmaK2At (K n w : ℕ) : Prop :=
  ∀ (S : Finset (BF ((n + 1) * w))) (F : (Fin ((n + 1) * w) → Bool) → Fin ((n + 1) * w) → Bool),
    IsSort F → SL S → (∀ p, IsWire S (fun z => F z p)) →
      ∃ (σ : Equiv.Perm (Fin (n + 1))) (c : Bool), 4 * w - K ≤ rlSide n w c σ S F

theorem phiLemmaK2_iff (K : ℕ) :
    PhiLemmaK2 K ↔ ∀ n w : ℕ, 2 ≤ n → 1 ≤ w → PhiLemmaK2At K n w := Iff.rfl

namespace K2Small

def a01 : BF 3 := fun x => xor (x 0) (x 1)
def a02 : BF 3 := fun x => xor (x 0) (x 2)
def gg : BF 3 := fun x => a01 x && a02 x
def mj : BF 3 := fun x => xor (gg x) (x 0)
def par : BF 3 := fun x => xor (a01 x) (x 2)
def an : BF 3 := fun x => mj x && par x
def orr : BF 3 := fun x => mj x || par x

/-- The sorter on 3 keys of 1 bit. -/
def Fs (z : Fin (3 * 1) → Bool) (p : Fin (3 * 1)) : Bool :=
  match p.val with
  | 0 => an z
  | 1 => mj z
  | _ => orr z

theorem isSortFs : IsSort Fs := by
  have : ∀ z : Fin (3 * 1) → Bool, (∃ π : Equiv.Perm (Fin 3), ∀ i, key (Fs z) i = key z (π i)) ∧
      ∀ i j : Fin 3, i ≤ j → val (key (Fs z) i) ≤ val (key (Fs z) j) := by decide
  exact this

/-- The family. -/
def S0 : Finset (BF 3) :=
  insert orr (insert an (insert par (insert mj (insert gg (insert a02 (insert a01 ∅))))))

theorem sl_S0 : SL S0 := by
  have h1 : SL (insert a01 (∅ : Finset (BF 3))) :=
    SL.step xor (fun x => x 0) (fun x => x 1) SL.empty (Or.inl (Or.inr ⟨0, rfl⟩))
      (Or.inl (Or.inr ⟨1, rfl⟩))
  have h2 : SL (insert a02 (insert a01 (∅ : Finset (BF 3)))) :=
    SL.step xor (fun x => x 0) (fun x => x 2) h1 (Or.inl (Or.inr ⟨0, rfl⟩))
      (Or.inl (Or.inr ⟨2, rfl⟩))
  have h3 : SL (insert gg (insert a02 (insert a01 (∅ : Finset (BF 3))))) :=
    SL.step (· && ·) a01 a02 h2 (Or.inr (by simp)) (Or.inr (by simp))
  have h4 : SL (insert mj (insert gg (insert a02 (insert a01 (∅ : Finset (BF 3)))))) :=
    SL.step xor gg (fun x => x 0) h3 (Or.inr (by simp)) (Or.inl (Or.inr ⟨0, rfl⟩))
  have h5 : SL (insert par (insert mj (insert gg (insert a02 (insert a01
      (∅ : Finset (BF 3))))))) :=
    SL.step xor a01 (fun x => x 2) h4 (Or.inr (by simp)) (Or.inl (Or.inr ⟨2, rfl⟩))
  have h6 : SL (insert an (insert par (insert mj (insert gg (insert a02 (insert a01
      (∅ : Finset (BF 3)))))))) :=
    SL.step (· && ·) mj par h5 (Or.inr (by simp)) (Or.inr (by simp))
  exact SL.step (· || ·) mj par h6 (Or.inr (by simp)) (Or.inr (by simp))

theorem wires_S0 : ∀ p, IsWire S0 (fun z => Fs z p) := by
  intro p
  obtain ⟨i, hi⟩ := p
  right
  match i, hi with
  | 0, h => 
    have : (fun z => Fs z ⟨0, h⟩) = an := rfl
    rw [this]; simp [S0]
  | 1, h =>
    have : (fun z => Fs z ⟨1, h⟩) = mj := rfl
    rw [this]; simp [S0]
  | 2, h =>
    have : (fun z => Fs z ⟨2, h⟩) = orr := rfl
    rw [this]; simp [S0]

/-! ### The span `VV = span (1, x0, x1, x2, gg)` and its kernel -/

def vg : Fin 5 → PV 3
  | 0 => 1
  | 1 => zv (fun x => x 0)
  | 2 => zv (fun x => x 1)
  | 3 => zv (fun x => x 2)
  | 4 => zv gg

def VV : Submodule (ZMod 2) (PV 3) := Submodule.span (ZMod 2) (Set.range vg)

theorem mem_VV (f : BF 3) (h : ∃ c0 c1 c2 c3 c4 : ZMod 2, ∀ x, zv f x =
    c0 + c1 * zv (fun x => x 0) x + c2 * zv (fun x => x 1) x + c3 * zv (fun x => x 2) x
      + c4 * zv gg x) : zv f ∈ VV := by
  obtain ⟨c0, c1, c2, c3, c4, h⟩ := h
  have : zv f = ∑ i, (![c0, c1, c2, c3, c4] i) • vg i := by
    funext x
    simp [Fin.sum_univ_five, vg, h x]
  rw [this]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

def kk (σ : Equiv.Perm (Fin 3)) : Fin 3 := σ.symm 2

theorem key_dec : ∀ σ : Equiv.Perm (Fin 3), ∀ c0 c1 c2 c3 c4 : ZMod 2,
    (∀ z : Fin (2 * 1) → Bool, (c0 + c1 * zv (fun x : Fin 3 → Bool => x 0) (psi 2 1 σ z)
      + c2 * zv (fun x : Fin 3 → Bool => x 1) (psi 2 1 σ z)
      + c3 * zv (fun x : Fin 3 → Bool => x 2) (psi 2 1 σ z) + c4 * zv gg (psi 2 1 σ z)) = 0) →
    ∀ x : Fin 3 → Bool, (c0 + c1 * zv (fun x : Fin 3 → Bool => x 0) x
      + c2 * zv (fun x : Fin 3 → Bool => x 1) x + c3 * zv (fun x : Fin 3 → Bool => x 2) x
      + c4 * zv gg x) = ![c1, c2, c3] (kk σ) * zv (fun x : Fin 3 → Bool => x (kk σ)) x := by
  decide

theorem kerOn_VV (σ : Equiv.Perm (Fin 3)) : kerOn (psi 2 1 σ) VV ≤ 1 := by
  have hle : VV ⊓ LinearMap.ker (Lψ (psi 2 1 σ)) ≤
      Submodule.span (ZMod 2) {zv (fun x : Fin 3 → Bool => x (kk σ))} := by
    intro v hv
    obtain ⟨h1, h2⟩ := hv
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).1 h1
    have h2 := LinearMap.mem_ker.1 h2
    have hv : ∀ x, v x = c 0 + c 1 * zv (fun x : Fin 3 → Bool => x 0) x
        + c 2 * zv (fun x : Fin 3 → Bool => x 1) x + c 3 * zv (fun x : Fin 3 → Bool => x 2) x
        + c 4 * zv gg x := by
      intro x
      rw [← hc]
      simp [Fin.sum_univ_five, vg]
    have h3 := key_dec σ (c 0) (c 1) (c 2) (c 3) (c 4) (by
      intro z
      rw [← hv]
      exact congrFun h2 z)
    rw [Submodule.mem_span_singleton]
    refine ⟨![c 1, c 2, c 3] (kk σ), ?_⟩
    funext x
    rw [hv x, h3 x]
    rfl
  unfold kerOn
  refine (Submodule.finrank_mono hle).trans ?_
  have := finrank_span_finset_le_card (R := ZMod 2)
    ({zv (fun x : Fin 3 → Bool => x (kk σ))} : Finset (PV 3))
  rw [Finset.coe_singleton, Finset.card_singleton] at this
  exact this

theorem base_le_VV : baseSet 3 ⊆ (VV : Set (PV 3)) := by
  rintro v (rfl | ⟨p, rfl⟩)
  · exact Submodule.subset_span ⟨0, rfl⟩
  · fin_cases p
    · exact Submodule.subset_span ⟨1, rfl⟩
    · exact Submodule.subset_span ⟨2, rfl⟩
    · exact Submodule.subset_span ⟨3, rfl⟩

theorem one_mem_VV : (1 : PV 3) ∈ VV := Submodule.subset_span ⟨0, rfl⟩

theorem usp_le_VV (S' O' : Finset (BF 3)) (h : ∀ s ∈ S', zv s ∈ VV ∨ norm s ∈ O') :
    usp S' O' ≤ VV := by
  unfold usp
  rw [Submodule.span_le]
  rintro v (hv | ⟨f, hf, rfl⟩)
  · exact base_le_VV hv
  · simp only [nonOut, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_image] at hf
    obtain ⟨⟨s, hs, rfl⟩, _, hO⟩ := hf
    rcases h s hs with h1 | h1
    · rcases zv_norm s with e | e
      · rw [SetLike.mem_coe, e]; exact h1
      · rw [SetLike.mem_coe, e]; exact Submodule.add_mem _ one_mem_VV h1
    · exact absurd h1 hO

/-! ### Side `false` and side `true` -/

theorem mem_S0 {s : BF 3} (h : s ∈ S0) : s = orr ∨ s = an ∨ s = par ∨ s = mj ∨ s = gg ∨
    s = a02 ∨ s = a01 := by
  simpa [S0] using h

theorem rl_false (σ : Equiv.Perm (Fin 3)) : rlSide 2 1 false σ S0 Fs = 0 := by
  have h1 : rlSide 2 1 false σ S0 Fs = rlNo 2 1 σ S0 Fs := by simp [rlSide]
  rw [h1, rlNo_eq]
  have hu : usp S0 (outClasses Fs) ≤ VV := by
    refine usp_le_VV _ _ ?_
    intro s hs
    rcases mem_S0 hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · right
      exact Finset.mem_image.2 ⟨⟨2, by decide⟩, Finset.mem_univ _, rfl⟩
    · right
      exact Finset.mem_image.2 ⟨⟨0, by decide⟩, Finset.mem_univ _, rfl⟩
    · left; exact mem_VV _ (by decide)
    · left; exact mem_VV _ (by decide)
    · left; exact mem_VV _ (by decide)
    · left; exact mem_VV _ (by decide)
    · left; exact mem_VV _ (by decide)
  have := (kerOn_mono (psi 2 1 σ) hu).trans (kerOn_VV σ)
  omega

theorem rl_true (σ : Equiv.Perm (Fin 3)) : rlSide 2 1 true σ S0 Fs = 0 := by
  have h1 : rlSide 2 1 true σ S0 Fs = rlNo 2 1 σ (S0.image dual) (dualSort Fs) := by
    simp [rlSide]
  rw [h1, rlNo_eq]
  have hu : usp (S0.image dual) (outClasses (dualSort Fs)) ≤ VV := by
    refine usp_le_VV _ _ ?_
    intro s hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
    rcases mem_S0 ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · right
      refine Finset.mem_image.2 ⟨⟨0, by decide⟩, Finset.mem_univ _, ?_⟩
      have : (fun z => dualSort Fs z ⟨0, by decide⟩) = dual orr := by decide
      rw [this]
    · right
      refine Finset.mem_image.2 ⟨⟨2, by decide⟩, Finset.mem_univ _, ?_⟩
      have : (fun z => dualSort Fs z ⟨2, by decide⟩) = dual an := by decide
      rw [this]
    · left; exact mem_VV _ (by decide)
    · left; exact mem_VV _ (by decide)
    · left; exact mem_VV _ (by decide)
    · left; exact mem_VV _ (by decide)
    · left; exact mem_VV _ (by decide)
  have := (kerOn_mono (psi 2 1 σ) hu).trans (kerOn_VV σ)
  omega

end K2Small

/-- **The smallest instance of lemma K is false**: 3 keys, 1 bit, `K = 3`. -/
theorem not_phiLemmaK2At_3_2_1 : ¬ PhiLemmaK2At 3 2 1 := by
  intro h
  obtain ⟨σ, c, hσ⟩ := h K2Small.S0 K2Small.Fs K2Small.isSortFs K2Small.sl_S0 K2Small.wires_S0
  cases c
  · have := K2Small.rl_false σ
    omega
  · have := K2Small.rl_true σ
    omega

/-- Hence `PhiLemmaK2 3` is false (and so is `PhiLemmaK2 K` for every `K ≤ 3`). -/
theorem not_phiLemmaK2_three : ¬ PhiLemmaK2 3 := fun h =>
  not_phiLemmaK2At_3_2_1 (h 2 1 le_rfl le_rfl)

theorem not_phiLemmaK2_of_le {K : ℕ} (hK : K ≤ 3) : ¬ PhiLemmaK2 K := by
  intro h
  obtain ⟨σ, c, hσ⟩ := h 2 1 le_rfl le_rfl K2Small.S0 K2Small.Fs K2Small.isSortFs K2Small.sl_S0
    K2Small.wires_S0
  cases c
  · have := K2Small.rl_false σ
    omega
  · have := K2Small.rl_true σ
    omega

end SortVsCheck
