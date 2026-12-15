module

public import SortVsCheck.Cell33ThinMask

/-!
# Isolated XOR mask: generic reductions (helper H1)

Small generic facts about the isolated XOR-type case of `ThinMaskedOpen3`
(`IsolatedMaskXorOpen`, `Cell33ThinMask.lean`).  See `data/isomask/H1_paper.md`.

* `thru_of_xorType`: `Thru t g f` holds for EVERY `f` when `g = op (z t) (h z)` with `op`
  XOR-type and `h` independent of `t`.  So the `Thru` clause of an XOR-type mask is vacuous.
* `maskedOp_xor_of_gate`: an XOR-type mask is just one gate `t ⊕ h` (with `h` a non-constant
  wire independent of `t`).
* `exact_of_fail`: in the setting of `ThinMaskedOpen3With`, if the five-class conclusion FAILS,
  then `t := 0` kills exactly `3` classes of `S2` and `t' := 0` kills exactly `1` class of
  `S2 | t := 0`.  (Uses only `lemma_K` and `Masked.drop_one`; holds for both mask types.)
-/

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits
open scoped Classical

/-- **The `Thru` clause is vacuous for an XOR-type gate.** -/
theorem thru_of_xorType {m : ℕ} {t : Fin m} {op : Bool → Bool → Bool} (hop : XorType op)
    {h : BF m} (hI : IndepOf t h) (f : BF m) :
    Mask.Thru t (fun z => op (z t) (h z)) f := by
  obtain ⟨γ, hγ⟩ := hop
  refine ⟨fun b z => f (upd t (xor γ (xor b (h z))) z), fun z => ?_⟩
  have e1 : h (upd t false z) = h z := hI z false
  have e2 : upd t (z t) (upd t false z) = z := by
    funext p
    by_cases hp : p = t
    · subst hp; simp [upd]
    · simp [upd, Function.update_of_ne hp]
  simp only [hγ, e1]
  have : xor γ (xor (xor γ (xor (z t) (h z))) (h z)) = z t := by
    cases γ <;> cases z t <;> cases h z <;> rfl
  rw [this, e2]

/-- **An XOR-type mask is one gate.**  If `S` contains `g = op (z t) (h z)`, `op` XOR-type,
`h` a non-constant wire independent of `t`, then `MaskedOp XorType t c S`. -/
theorem maskedOp_xor_of_gate {m : ℕ} {t : Fin m} {c : Bool} {S : Finset (BF m)}
    {op : Bool → Bool → Bool} (hop : XorType op) {h : BF m} (hw : IsWire S h)
    (hI : IndepOf t h) (hnc : ¬∃ b, h = fun _ => b)
    (hg : (fun z => op (z t) (h z)) ∈ S) (hgT : ¬Triv (fun z => op (z t) (h z))) :
    MaskedOp XorType t c S := by
  obtain ⟨γ, hγ⟩ := hop
  -- `h` takes both values
  have hboth : ∃ z₁ z₂, h z₁ ≠ h z₂ := by
    by_contra hc
    push Not at hc
    exact hnc ⟨h (fun _ => false), funext fun z => hc z _⟩
  obtain ⟨z₁, z₂, hz⟩ := hboth
  refine ⟨_, hg, op, h, ⟨γ, hγ⟩, hw, hI, rfl, hgT, ?_, fun f _ _ => thru_of_xorType ⟨γ, hγ⟩ hI f,
    Or.inr ?_⟩
  · intro hdep
    have := hdep z₁ (!(z₁ t))
    simp only [hγ, upd_same, hI z₁] at this
    cases γ <;> cases z₁ t <;> cases h z₁ <;> simp at this
  · rintro ⟨b, hb⟩
    have k1 := congrFun hb z₁
    have k2 := congrFun hb z₂
    simp only [precomp, hγ, upd_same] at k1 k2
    have i1 : h (upd t c z₁) = h z₁ := hI z₁ c
    have i2 : h (upd t c z₂) = h z₂ := hI z₂ c
    rw [i1] at k1
    rw [i2] at k2
    apply hz
    cases γ <;> cases c <;> cases e1 : h z₁ <;> cases e2 : h z₂ <;> simp_all

/-- **Exactness when the conclusion fails.**  In the setting of `ThinMaskedOpen3With` (thin `g`,
`|KSet| = 3`, `Masked t' false (S2 | t := 0)`), if fewer than five classes die under
`x := 0, y := 0`, then `t := 0` kills exactly `3` classes of `S2` and `t' := 0` kills exactly one
class of `S2 | t := 0`. -/
theorem exact_of_fail {m : ℕ} {S2 : Finset (BF m)} {x y : Fin m} (hxy : x ≠ y)
    {g : BF m} {t t' : Fin m} (hg : g ∈ S2) (hgT : ¬Triv g) (hgP : ¬Sym2 x y g)
    (hrel : (t = x ∧ t' = y) ∨ (t = y ∧ t' = x))
    (hgc : ∀ c, Triv (precomp (upd t c) g) ∨ ∃ h ∈ S2, ¬Triv h ∧ Sym2 x y h ∧
      norm (precomp (upd t c) h) = norm (precomp (upd t c) g))
    (hK : (KSet S2 x y g).card = 3)
    (hM : Mask.Masked t' false (S2.image (precomp (upd t false))))
    (hfail : ¬ (N ((S2.image (precomp (upd x false))).image (precomp (upd y false))) + 5
      ≤ N S2)) :
    N (S2.image (precomp (upd t false))) + 3 = N S2 ∧
      N ((S2.image (precomp (upd t false))).image (precomp (upd t' false))) + 1 =
        N (S2.image (precomp (upd t false))) := by
  have ht : t = x ∨ t = y := by rcases hrel with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  have hA := lemma_K hxy ht hg hgT hgP (hgc false)
  have hB := hM.drop_one
  rcases hrel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · constructor <;> omega
  · rw [image_upd_swap S2 hxy] at hfail
    constructor <;> omega

end SortVsCheck
