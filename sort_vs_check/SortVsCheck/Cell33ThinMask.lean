module

public import SortVsCheck.Cell33EightRest

/-!
# `ThinMaskedOpen3`: a split into a proved case and one isolated open case

`ThinMaskedOpen3` (`Cell33Eight.lean`) asks for five classes under `x := 0, y := 0` once the
top `i` is fixed, `g` is a thin first non-symmetric gate (`|KSet| = 3`) and `S2 | t := 0` is
`Mask.Masked` at `t'`.  Two facts are generic (no sorter input):

* `lemma_K` gives three classes under `t := 0` (this is `|KSet| = 3`);
* `Mask.TwoKill t' false (S2 | t := 0)` gives two more under `t' := 0` (`TwoKill.drop`).

So the only case in which a sorter must be used is a masked family that is NOT `TwoKill`:
`IsolatedMaskOpen`.  `thinMaskedOpen3_of_cases : IsolatedMaskOpen → ThinMaskedOpen3`.

`masked_pureReader` and `twoKill_of_readers` identify the isolated case: the masked family has a
single class of "pure readers" of `t'` (gates `op (z t') (h z)` with `h` independent of `t'`).
Data (`data/cell33/THINMASK.md`): `TwoKill` holds in every stored instance, so
`IsolatedMaskImpossible` (the hypotheses are contradictory) is consistent with the data.
-/

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits
open scoped Classical

/-- Fixing two different variables commutes on families. -/
theorem image_upd_swap {m : ℕ} (S : Finset (BF m)) {x y : Fin m} (hxy : x ≠ y) (c d : Bool) :
    (S.image (precomp (upd x c))).image (precomp (upd y d)) =
      (S.image (precomp (upd y d))).image (precomp (upd x c)) := by
  rw [Finset.image_image, Finset.image_image]
  congr 1
  funext f z
  change f (upd x c (upd y d z)) = f (upd y d (upd x c z))
  simp only [upd]
  rw [Function.update_comm hxy.symm d c z]

/-- **Generic five-kill step, `TwoKill` case.**  With a thin first non-symmetric gate
(`|KSet| = 3`) and a `TwoKill` at `t'` after `t := false`, fixing `x` and `y` to `0` loses five
classes.  No sorter hypothesis is needed. -/
theorem five_of_twoKill {m : ℕ} {S : Finset (BF m)} {x y : Fin m} (hxy : x ≠ y)
    {g : BF m} {t t' : Fin m} (hg : g ∈ S) (hgT : ¬Triv g) (hgP : ¬Sym2 x y g)
    (hrel : (t = x ∧ t' = y) ∨ (t = y ∧ t' = x))
    (hgc : ∀ c, Triv (precomp (upd t c) g) ∨ ∃ h ∈ S, ¬Triv h ∧ Sym2 x y h ∧
      norm (precomp (upd t c) h) = norm (precomp (upd t c) g))
    (hK : (KSet S x y g).card = 3)
    (hT : Mask.TwoKill t' false (S.image (precomp (upd t false)))) :
    N ((S.image (precomp (upd x false))).image (precomp (upd y false))) + 5 ≤ N S := by
  have ht : t = x ∨ t = y := by rcases hrel with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  have hA := lemma_K hxy ht hg hgT hgP (hgc false)
  have hB := hT.drop
  rcases hrel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · omega
  · rw [image_upd_swap S hxy.symm] at hB
    omega

/-! ### Pure readers and `TwoKill` -/

/-- A gate of `S` that is a function of `t` and one `t`-independent wire. -/
def PureReader {m : ℕ} (t : Fin m) (S : Finset (BF m)) (f : BF m) : Prop :=
  f ∈ S ∧ ¬Triv f ∧ ¬IndepOf t f ∧ ∃ (op : Bool → Bool → Bool) (h : BF m), IsWire S h ∧
    IndepOf t h ∧ f = fun z => op (z t) (h z)

/-- The masking gate of a masked family is a pure reader. -/
theorem masked_pureReader {m : ℕ} {t : Fin m} {c : Bool} {S : Finset (BF m)}
    (h : Mask.Masked t c S) : ∃ g, PureReader t S g := by
  obtain ⟨g, hg, op, h, hw, hI, hge, hgT, hgI, -, -⟩ := h
  exact ⟨g, hg, hgT, hgI, op, h, hw, hI, hge⟩

/-- Two pure readers of different classes give a `TwoKill`. -/
theorem twoKill_of_readers {m : ℕ} {t : Fin m} {c : Bool} {S : Finset (BF m)} {a₁ a₂ : BF m}
    (h1 : PureReader t S a₁) (h2 : PureReader t S a₂) (hne : norm a₁ ≠ norm a₂) :
    Mask.TwoKill t c S := by
  obtain ⟨hg1, hT1, hI1, op1, k1, hw1, hk1, e1⟩ := h1
  obtain ⟨hg2, hT2, hI2, op2, k2, hw2, hk2, e2⟩ := h2
  refine ⟨a₁, hg1, a₂, hg2, hT1, hT2, hne, ?_⟩
  have key : ∀ (a : BF m) (op : Bool → Bool → Bool) (k : BF m), IsWire S k → IndepOf t k →
      a = (fun z => op (z t) (k z)) → ¬IndepOf t a →
      Triv (precomp (upd t c) a) ∨ ∃ w ∈ S, ¬Triv w ∧ norm w ≠ norm a₁ ∧ norm w ≠ norm a₂ ∧
        norm (precomp (upd t c) w) = norm (precomp (upd t c) a) := by
    intro a op k hw hk ea hIa
    rcases Mask.kill_g c hw hk ea with hT | ⟨w, hwS, hwT, hwI, hwe⟩
    · exact Or.inl hT
    · refine Or.inr ⟨w, hwS, hwT, ?_, ?_, hwe⟩
      · exact fun e => hI1 (Mask.indepOf_congr e hwI)
      · exact fun e => hI2 (Mask.indepOf_congr e hwI)
  intro a ha
  rcases ha with rfl | rfl
  · exact key _ op1 k1 hw1 hk1 e1 hI1
  · exact key _ op2 k2 hw2 hk2 e2 hI2

/-- Without `TwoKill`, all pure readers of `t` lie in a single class. -/
theorem readers_one_class {m : ℕ} {t : Fin m} {c : Bool} {S : Finset (BF m)}
    (hn : ¬Mask.TwoKill t c S) {a₁ a₂ : BF m} (h1 : PureReader t S a₁) (h2 : PureReader t S a₂) :
    norm a₁ = norm a₂ := by
  by_contra hne
  exact hn (twoKill_of_readers h1 h2 hne)

/-! ### The split -/

/-- `ThinMaskedOpen3` with one more hypothesis `P` on the masked family `S2 | t := 0` and `t'`. -/
def ThinMaskedOpen3With (P : ∀ _m : ℕ, Finset (BF _m) → Fin _m → Prop) : Prop :=
  ∀ (w : ℕ) (F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool)
    (S : Finset (BF (3 * (w + 2)))), IsSort F → SL S → (∀ p, IsWire S (fun z => F z p)) →
    ∀ (i a b : Fin 3), a ≠ b → i ≠ a → i ≠ b →
    N (S.image (precomp (upd (pos i 0) false))) + 3 ≤ N S →
    ∀ (S2 : Finset (BF (3 * (w + 2)))), S2 = S.image (precomp (upd (pos i 0) false)) →
    ∀ (g : BF (3 * (w + 2))) (t t' : Fin (3 * (w + 2))), g ∈ S2 → ¬Triv g →
      ¬Sym2 (pos a 0) (pos b 0) g →
      ((t = pos a 0 ∧ t' = pos b 0) ∨ (t = pos b 0 ∧ t' = pos a 0)) →
      (∀ c, Triv (precomp (upd t c) g) ∨ ∃ h ∈ S2, ¬Triv h ∧ Sym2 (pos a 0) (pos b 0) h ∧
        norm (precomp (upd t c) h) = norm (precomp (upd t c) g)) →
      (KSet S2 (pos a 0) (pos b 0) g).card = 3 →
      Mask.Masked t' false (S2.image (precomp (upd t false))) →
      P _ (S2.image (precomp (upd t false))) t' →
      N ((S2.image (precomp (upd (pos a 0) false))).image (precomp (upd (pos b 0) false))) + 5
        ≤ N S2

theorem thinMaskedOpen3_with_true : ThinMaskedOpen3 → ThinMaskedOpen3With (fun _ _ _ => True) :=
  fun H w F S hF hS hW i a b hab hia hib hk S2 e g t t' hg hgT hgP hrel hgc hK hM _ =>
    H w F S hF hS hW i a b hab hia hib hk S2 e g t t' hg hgT hgP hrel hgc hK hM

theorem thinMaskedOpen3_of_with_true : ThinMaskedOpen3With (fun _ _ _ => True) → ThinMaskedOpen3 :=
  fun H w F S hF hS hW i a b hab hia hib hk S2 e g t t' hg hgT hgP hrel hgc hK hM =>
    H w F S hF hS hW i a b hab hia hib hk S2 e g t t' hg hgT hgP hrel hgc hK hM trivial

/-- **PROVED case.**  If `S2 | t := 0` has a `TwoKill` at `t'`, the five classes exist (generic). -/
theorem thinMaskedOpen3_twoKill :
    ThinMaskedOpen3With (fun m S t' => Mask.TwoKill t' false S) := by
  intro w F S hF hS hW i a b hab hia hib hk S2 e g t t' hg hgT hgP hrel hgc hK hM hT
  have hxy : (pos a 0 : Fin (3 * (w + 2))) ≠ pos b 0 := fun h => hab (pos_injective h).1
  subst e
  exact five_of_twoKill hxy hg hgT hgP hrel hgc hK hT

/-- **OPEN (isolated mask) — FALSE AS STATED: the H3 mux lift `data/isomask_h3/lift_3_3_1_i0.json` (k2 lead; XOR mask, KSet card 3, conclusion kill 4 < 5) meets all hypotheses; it has a single top kill of 657, so the corrected `NoKill4` version (`Cell33ThinMaskS.lean`) excludes it.**  Masked, thin, and NOT `TwoKill`: the masked family has exactly one
class of pure readers of `t'` and no second class dies when `t'` is fixed.  Not proved; no instance
in the data (`data/cell33/THINMASK.md`). -/
def IsolatedMaskOpen : Prop :=
  ThinMaskedOpen3With (fun m S t' => ¬Mask.TwoKill t' false S)

/-- **FALSE (impossibility):** explicit isolated families exist (`data/cell33/isolated_example_xor.json`, `isolated_example_and.json`). **Was: OPEN, stronger (impossibility).**  The hypotheses of `IsolatedMaskOpen` contradict the
sorter structure. -/
def IsolatedMaskImpossible : Prop :=
  ∀ (w : ℕ) (F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool)
    (S : Finset (BF (3 * (w + 2)))), IsSort F → SL S → (∀ p, IsWire S (fun z => F z p)) →
    ∀ (i a b : Fin 3), a ≠ b → i ≠ a → i ≠ b →
    N (S.image (precomp (upd (pos i 0) false))) + 3 ≤ N S →
    ∀ (S2 : Finset (BF (3 * (w + 2)))), S2 = S.image (precomp (upd (pos i 0) false)) →
    ∀ (g : BF (3 * (w + 2))) (t t' : Fin (3 * (w + 2))), g ∈ S2 → ¬Triv g →
      ¬Sym2 (pos a 0) (pos b 0) g →
      ((t = pos a 0 ∧ t' = pos b 0) ∨ (t = pos b 0 ∧ t' = pos a 0)) →
      (∀ c, Triv (precomp (upd t c) g) ∨ ∃ h ∈ S2, ¬Triv h ∧ Sym2 (pos a 0) (pos b 0) h ∧
        norm (precomp (upd t c) h) = norm (precomp (upd t c) g)) →
      (KSet S2 (pos a 0) (pos b 0) g).card = 3 →
      Mask.Masked t' false (S2.image (precomp (upd t false))) →
      ¬Mask.TwoKill t' false (S2.image (precomp (upd t false))) → False

theorem isolatedMaskOpen_of_impossible (H : IsolatedMaskImpossible) : IsolatedMaskOpen :=
  fun w F S hF hS hW i a b hab hia hib hk S2 e g t t' hg hgT hgP hrel hgc hK hM hn =>
    (H w F S hF hS hW i a b hab hia hib hk S2 e g t t' hg hgT hgP hrel hgc hK hM hn).elim

/-- **The split.**  `ThinMaskedOpen3` follows from the single isolated case. -/
theorem thinMaskedOpen3_of_cases (H : IsolatedMaskOpen) : ThinMaskedOpen3 := by
  refine thinMaskedOpen3_of_with_true ?_
  intro w F S hF hS hW i a b hab hia hib hk S2 e g t t' hg hgT hgP hrel hgc hK hM _
  by_cases hT : Mask.TwoKill t' false (S2.image (precomp (upd t false)))
  · exact thinMaskedOpen3_twoKill w F S hF hS hW i a b hab hia hib hk S2 e g t t' hg hgT hgP hrel
      hgc hK hM hT
  · exact H w F S hF hS hW i a b hab hia hib hk S2 e g t t' hg hgT hgP hrel hgc hK hM hT

/-- Consequences: `strictSeparation_three_all_of_thin` with the isolated case instead. -/
theorem strictSeparation_three_all_of_isolated (H : IsolatedMaskOpen) (k : ℕ) :
    StrictSeparation 3 (2 + k) :=
  strictSeparation_three_all_of_thin (thinMaskedOpen3_of_cases H) k

/-! ### Splitting the isolated case by the type of the mask gate -/

/-- XOR-type binary operation: `xor` or `xnor`. -/
def XorType (op : Bool → Bool → Bool) : Prop := ∃ γ : Bool, ∀ a b, op a b = xor γ (xor a b)

/-- AND-type binary operation: `((a ⊕ α) ∧ (b ⊕ β)) ⊕ γ` (the eight "and-type" operations). -/
def AndType (op : Bool → Bool → Bool) : Prop :=
  ∃ α β γ : Bool, ∀ a b, op a b = xor γ ((xor α a) && (xor β b))

/-- `Mask.Masked` with the mask operation constrained by `P`. -/
def MaskedOp {m : ℕ} (P : (Bool → Bool → Bool) → Prop) (t : Fin m) (c : Bool)
    (S : Finset (BF m)) : Prop :=
  ∃ g ∈ S, ∃ (op : Bool → Bool → Bool) (h : BF m), P op ∧ IsWire S h ∧ IndepOf t h ∧
    g = (fun z => op (z t) (h z)) ∧ ¬Triv g ∧ ¬IndepOf t g ∧
    (∀ f ∈ S, ¬Triv f → Mask.Thru t g f) ∧
    ((∀ f ∈ S, ¬Triv f → ¬IndepOf t f → norm f = norm g) ∨
      ¬∃ b, precomp (upd t c) g = fun _ => b)

theorem maskedOp_masked {m : ℕ} {P : (Bool → Bool → Bool) → Prop} {t : Fin m} {c : Bool}
    {S : Finset (BF m)} (h : MaskedOp P t c S) : Mask.Masked t c S := by
  obtain ⟨g, hg, op, h, -, r⟩ := h
  exact ⟨g, hg, op, h, r⟩

/-- The mask operation depends on both arguments, so it is XOR-type or AND-type. -/
theorem masked_split {m : ℕ} {t : Fin m} {c : Bool} {S : Finset (BF m)}
    (hM : Mask.Masked t c S) : MaskedOp AndType t c S ∨ MaskedOp XorType t c S := by
  obtain ⟨g, hg, op, h, hw, hI, hge, hgT, hgI, hth, hdis⟩ := hM
  have key : ∀ op : Bool → Bool → Bool, ¬(AndType op ∨ XorType op) →
      (∀ a b, op a b = op a false) ∨ (∀ a b, op a b = op false b) := by
    unfold AndType XorType
    decide
  by_cases hA : AndType op
  · exact Or.inl ⟨g, hg, op, h, hA, hw, hI, hge, hgT, hgI, hth, hdis⟩
  by_cases hX : XorType op
  · exact Or.inr ⟨g, hg, op, h, hX, hw, hI, hge, hgT, hgI, hth, hdis⟩
  exfalso
  rcases key op (by tauto) with e | e
  · apply hgT
    have : g = fun z => (fun a => op a false) (z t) := by
      subst hge; funext z; exact e _ _
    rw [this]
    exact triv_comp (fun a => op a false) (triv_proj t)
  · apply hgI
    subst hge
    intro z c'
    simp only [e _ (h _), e _ (h z), hI z c']

/-- **OPEN, AND-type sub-case of the isolated mask** (no counterexample known; the corrected version is `IsolatedMaskAndOpenS`). -/
def IsolatedMaskAndOpen : Prop :=
  ThinMaskedOpen3With (fun m S t' => ¬Mask.TwoKill t' false S ∧ MaskedOp AndType t' false S)

/-- **XOR-type sub-case of the isolated mask — FALSE AS STATED: the H3 mux lift `data/isomask_h3/lift_3_3_1_i0.json` (k2 lead; XOR mask, KSet card 3, conclusion kill 4 < 5) meets all hypotheses; it has a single top kill of 657, so the corrected `NoKill4` version (`Cell33ThinMaskS.lean`) excludes it.** -/
def IsolatedMaskXorOpen : Prop :=
  ThinMaskedOpen3With (fun m S t' => ¬Mask.TwoKill t' false S ∧ MaskedOp XorType t' false S)

theorem isolatedMaskOpen_of_split (HA : IsolatedMaskAndOpen) (HX : IsolatedMaskXorOpen) :
    IsolatedMaskOpen :=
  fun w F S hF hS hW i a b hab hia hib hk S2 e g t t' hg hgT hgP hrel hgc hK hM hn =>
    (masked_split hM).elim
      (fun ha => HA w F S hF hS hW i a b hab hia hib hk S2 e g t t' hg hgT hgP hrel hgc hK hM
        ⟨hn, ha⟩)
      (fun hx => HX w F S hF hS hW i a b hab hia hib hk S2 e g t t' hg hgT hgP hrel hgc hK hM
        ⟨hn, hx⟩)

theorem strictSeparation_three_all_of_split (HA : IsolatedMaskAndOpen)
    (HX : IsolatedMaskXorOpen) (k : ℕ) : StrictSeparation 3 (2 + k) :=
  strictSeparation_three_all_of_isolated (isolatedMaskOpen_of_split HA HX) k

end SortVsCheck
