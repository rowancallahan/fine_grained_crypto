module

public import SortVsCheck.AstraMaskRank

/-! # The AND-masked last top: forced shape and a case reduction of `MuxLowerOpen`

Results (no new axioms):

* `maskedOp_nonconst`: a masked family with two distinct top-dependent classes has a mask
  gate that stays nonconstant under the fixing.
* `twoTopZeroW_and_structure`: for the double-zero residual, an AND-type mask at the last top
  is forced to be `g = γ ⊕ (¬t' ∧ (β ⊕ h))` (live at `t' = 0`, constant `γ` at `t' = 1`),
  with a nontrivial independent partner `h` in the family that is `β`-enabled on every
  all-zero-top row where the singled key is strictly below another.
  The other AND shape, live at `t' = 1` (the usual multiplexer), is thereby excluded.
* `muxResidualLower_two_of_cases`: `MuxResidualLower w 2` follows from two named statements,
  one per mask type, about the tight double-zero residual (exactly `B + 1` classes).
-/

@[expose] public section

namespace SortVsCheck
open scoped Classical

/-- A masked family with two distinct, nontrivial, `t`-dependent classes has a mask gate
that does not become constant when `t := c`. -/
theorem maskedOp_nonconst {m : ℕ} {P : (Bool → Bool → Bool) → Prop} {t : Fin m} {c : Bool}
    {T : Finset (BF m)} (hm : MaskedOp P t c T)
    {f₁ f₂ : BF m} (h1 : f₁ ∈ T) (h2 : f₂ ∈ T) (t1 : ¬Triv f₁) (t2 : ¬Triv f₂)
    (d1 : ¬IndepOf t f₁) (d2 : ¬IndepOf t f₂) (hne : norm f₁ ≠ norm f₂) :
    ∃ g ∈ T, ∃ (op : Bool → Bool → Bool) (h : BF m), P op ∧ IsWire T h ∧ IndepOf t h ∧
      g = (fun z => op (z t) (h z)) ∧ ¬Triv g ∧ ¬IndepOf t g ∧
      (∀ f ∈ T, ¬Triv f → Mask.Thru t g f) ∧ ¬∃ b, precomp (upd t c) g = fun _ => b := by
  obtain ⟨g, hg, op, h, hP, hw, hI, hge, hgT, hgI, hth, hdis⟩ := hm
  refine ⟨g, hg, op, h, hP, hw, hI, hge, hgT, hgI, hth, ?_⟩
  rcases hdis with hd | hd
  · exact absurd ((hd f₁ h1 t1 d1).trans (hd f₂ h2 t2 d2).symm) hne
  · exact hd

/-- The AND-masked double-zero residual has the forced shape `g = γ ⊕ (¬t' ∧ (β ⊕ h))`. -/
theorem twoTopZeroW_and_structure {w : ℕ} (hw : 2 ≤ w + 1)
    {S : Finset (BF (3 * (w + 2)))} {F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool}
    (hF : IsSort (n := 3) (w := w + 2) F) (hW : ∀ p, IsWire S (fun z => F z p))
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hm : MaskedOp AndType (pos k 0) false (twoTopZeroW S i j)) :
    ∃ g ∈ twoTopZeroW S i j, ∃ (β γ : Bool) (h : BF (3 * (w + 2))),
      h ∈ twoTopZeroW S i j ∧ ¬Triv h ∧ IndepOf (pos k 0) h ∧
      (∀ z, g z = xor γ (xor true (z (pos k 0)) && xor β (h z))) ∧
      ¬Triv g ∧ ¬IndepOf (pos k 0) g ∧
      (∀ f ∈ twoTopZeroW S i j, ¬Triv f → Mask.Thru (pos k 0) g f) ∧
      (∀ z, g (upd (pos k 0) true z) = γ) ∧
      (∀ z : Fin (3 * (w + 2)) → Bool,
        (let x := zero (∅ : Finset (Fin 3)) z; ∃ a, val (key x k) < val (key x a)) →
        xor β (h z) = true) := by
  let t : Fin (3 * (w + 2)) := pos k 0
  have hT : twoTopZeroW S i j = S.image (precomp (zero ({k} : Finset (Fin 3)))) := by
    have hR := univ_erase_pair i j k hjk hij hik
    have hz : ({j, k} : Finset (Fin 3)).erase j = {k} := by ext a; simp [hjk]
    rw [← hz, ← image_zero_upd, zero_pair_eq S hR]
    rfl
  have hl (l : Fin (w + 1)) : ¬Triv (maxLowResidual F k l) :=
    fun h => (maxLowResidual_zero_classes hF k).1 l (triv_cmp _ (upd_atom t false) h)
  have hmem (l : Fin (w + 1)) : maxLowResidual F k l ∈ twoTopZeroW S i j := by
    rw [hT]
    exact (isWire_cmp _ (zero_atom {k}) (hW (pos 2 l.succ))).resolve_left
      (fun h => hl l (atom_triv h))
  have hdep (l : Fin (w + 1)) : ¬IndepOf t (maxLowResidual F k l) := by
    intro hI
    apply hl l
    have e1 := maxLowResidual_one_literal hF k l
    have e2 : precomp (upd t true) (maxLowResidual F k l) = maxLowResidual F k l :=
      funext fun z => hI z true
    refine Or.inr ⟨pos k l.succ, false, ?_⟩
    rw [← e2, e1]
    funext z
    simp
  let l₀ : Fin (w + 1) := ⟨0, by omega⟩
  let l₁ : Fin (w + 1) := ⟨1, by omega⟩
  have hne : norm (maxLowResidual F k l₀) ≠ norm (maxLowResidual F k l₁) := by
    intro he
    have := (maxLowResidual_zero_classes hF k).2 (cmp_congr (upd t false) he)
    have hv := congrArg Fin.val this
    change 0 = 1 at hv
    omega
  obtain ⟨g, hg, op, h, hAnd, hwh, hI, hge, hgT, hgI, hth, hnc⟩ :=
    maskedOp_nonconst hm (hmem l₀) (hmem l₁) (hl l₀) (hl l₁) (hdep l₀) (hdep l₁) hne
  have hAnd0 := hAnd
  obtain ⟨α, β, γ, hop⟩ := hAnd
  have hα : α = true := by
    cases α
    · exfalso
      apply hnc
      refine ⟨γ, funext fun z => ?_⟩
      rw [hge]
      change op ((upd t false z) t) (h (upd t false z)) = γ
      rw [upd_same, hop]
      simp
    · rfl
  subst hα
  have hgz : ∀ z, g z = xor γ (xor true (z t) && xor β (h z)) := fun z => by
    rw [hge]; exact hop _ _
  -- the partner is nontrivial
  have hhT : ¬Triv h := by
    intro hh
    rcases hh with ⟨b0, hb0⟩ | ⟨p, b, hb⟩
    · apply hgT
      have e : g = fun y => (fun a => xor γ (xor true a && xor β b0))
          ((fun z : Fin (3 * (w + 2)) → Bool => z t) y) := by
        funext z; rw [hgz, hb0]
      rw [e]
      exact triv_comp (fun a => xor γ (xor true a && xor β b0)) (triv_proj t)
    · by_cases hpt : p = t
      · subst hpt
        have h1 := hI (fun _ => false) true
        rw [hb] at h1
        simp [t] at h1
      · apply twoTopZeroW_and_mask_no_literal hw hF hW hij hik hjk (p := p) hpt hAnd0 b
        intro f hf hft
        have e : (fun z => op (z (pos k 0)) (xor b (z p))) = g := by
          rw [hge, hb]
        rw [e]
        exact hth f hf hft
  have hhmem : h ∈ twoTopZeroW S i j :=
    hwh.resolve_left fun ha => hhT (atom_triv ha)
  refine ⟨g, hg, β, γ, h, hhmem, hhT, hI, hgz, hgT, hgI, hth, ?_, ?_⟩
  · intro z
    rw [hgz]
    simp [t]
  · intro z hz
    have hhg : ∀ l, Mask.Thru (pos k 0)
        (fun z => xor γ (xor true (z (pos k 0)) && xor β (h z))) (maxLowResidual F k l) := by
      intro l
      have e : (fun z => xor γ (xor true (z (pos k 0)) && xor β (h z))) = g :=
        funext fun z => (hgz z).symm
      rw [e]
      exact hth _ (hmem l) (hl l)
    exact lastTop_and_partner_enabled hF k h hI true β γ hhg z hz

/-! ## Case reduction of `MuxLowerOpen`

The tight double-zero residual is masked (`muxResidual_tight`); the mask gate is AND-type or
XOR-type (`masked_split`).  Each type is one named statement. -/

/-- No tight double-zero residual (exactly `B + 1` classes) carries an AND-type mask on the
last top.  By `twoTopZeroW_and_structure` the mask would have the shape
`γ ⊕ (¬t' ∧ (β ⊕ h))`. -/
def AndTightImpossible (w : ℕ) : Prop :=
  ∀ B : ℕ, SortFamBound 3 (w + 1) B →
    ∀ (S : Finset (BF (3 * (w + 2)))) (F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool),
      IsSort (n := 3) (w := w + 2) F → SL S → (∀ p, IsWire S (fun z => F z p)) →
      ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
        MaskedOp AndType (pos k 0) false (twoTopZeroW S i j) →
        N (twoTopZeroW S i j) ≠ B + 1

/-- The same for an XOR-type mask. -/
def XorTightImpossible (w : ℕ) : Prop :=
  ∀ B : ℕ, SortFamBound 3 (w + 1) B →
    ∀ (S : Finset (BF (3 * (w + 2)))) (F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool),
      IsSort (n := 3) (w := w + 2) F → SL S → (∀ p, IsWire S (fun z => F z p)) →
      ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
        MaskedOp XorType (pos k 0) false (twoTopZeroW S i j) →
        N (twoTopZeroW S i j) ≠ B + 1

/-- `MuxResidualLower w 2` from the two mask-type statements. -/
theorem muxResidualLower_two_of_cases {w : ℕ} (hA : AndTightImpossible w)
    (hX : XorTightImpossible w) : MuxResidualLower w 2 := by
  intro B hB S F hF hS hW i j hij
  obtain ⟨k, hki, hkj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
    revert i j; decide
  have h1 := (muxResidual_lastTop hB hF hS hW hij hki.symm hkj.symm).1
  by_contra hlt
  have hN : N (twoTopZeroW S i j) = B + 1 := by omega
  have hmask := (muxResidual_tight hB hF hS hW hij hki.symm hkj.symm hN).2.2.2
  rcases masked_split hmask with ha | hx
  · exact hA B hB S F hF hS hW i j k hij hki.symm hkj.symm ha hN
  · exact hX B hB S F hF hS hW i j k hij hki.symm hkj.symm hx hN

/-- Hence the full target from the two statements, at every width. -/
theorem muxLowerOpen_of_cases (hA : ∀ w, AndTightImpossible w) (hX : ∀ w, XorTightImpossible w) :
    MuxLowerOpen := fun w => muxResidualLower_two_of_cases (hA w) (hX w)

end SortVsCheck
