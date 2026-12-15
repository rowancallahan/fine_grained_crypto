module

public import SortVsCheck.Cell33ThinFix
public import SortVsCheck.Cell33ThinMask

/-!
# The isolated-mask split, corrected (`NoKill4`)

`IsolatedMaskOpen`, `IsolatedMaskXorOpen` (and `ThinMaskedOpen3`) are FALSE as stated: the H3 mux
lift `data/isomask_h3/lift_3_3_1_i0.json` (k2 lead) meets all hypotheses with conclusion kill 4.
It has a single top kill of 657, so it is excluded by `NoKill4` (`Cell33ThinFix.lean`), which is
all the width step needs (`widthStep_three_eight_of_thinS`). Here the split is redone with `NoKill4`.
-/

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits
open scoped Classical

/-- `ThinMaskedOpen3S` with one more hypothesis `P` on `S2 | t := 0` and `t'`. -/
def ThinMaskedOpen3SWith (P : ∀ _m : ℕ, Finset (BF _m) → Fin _m → Prop) : Prop :=
  ∀ (w : ℕ) (F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool)
    (S : Finset (BF (3 * (w + 2)))), IsSort F → SL S → (∀ p, IsWire S (fun z => F z p)) →
    ∀ (i a b : Fin 3), a ≠ b → i ≠ a → i ≠ b →
    N (S.image (precomp (upd (pos i 0) false))) + 3 ≤ N S → NoKill4 S →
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

/-- **OPEN (isolated mask, corrected).** -/
def IsolatedMaskOpenS : Prop := ThinMaskedOpen3SWith (fun m S t' => ¬Mask.TwoKill t' false S)

/-- **OPEN, AND-type sub-case (corrected).** -/
def IsolatedMaskAndOpenS : Prop :=
  ThinMaskedOpen3SWith (fun m S t' => ¬Mask.TwoKill t' false S ∧ MaskedOp AndType t' false S)

/-- **OPEN, XOR-type sub-case (corrected).** -/
def IsolatedMaskXorOpenS : Prop :=
  ThinMaskedOpen3SWith (fun m S t' => ¬Mask.TwoKill t' false S ∧ MaskedOp XorType t' false S)

/-- The corrected split: `ThinMaskedOpen3S` follows from the isolated case alone. -/
theorem thinMaskedOpen3S_of_cases (H : IsolatedMaskOpenS) : ThinMaskedOpen3S := by
  intro w F S hF hS hW i a b hab hia hib hk hN S2 e g t t' hg hgT hgP hrel hgc hK hM
  by_cases hT : Mask.TwoKill t' false (S2.image (precomp (upd t false)))
  · exact thinMaskedOpen3_twoKill w F S hF hS hW i a b hab hia hib hk S2 e g t t' hg hgT hgP hrel
      hgc hK hM hT
  · exact H w F S hF hS hW i a b hab hia hib hk hN S2 e g t t' hg hgT hgP hrel hgc hK hM hT

theorem isolatedMaskOpenS_of_split (HA : IsolatedMaskAndOpenS) (HX : IsolatedMaskXorOpenS) :
    IsolatedMaskOpenS :=
  fun w F S hF hS hW i a b hab hia hib hk hN S2 e g t t' hg hgT hgP hrel hgc hK hM hn =>
    (masked_split hM).elim
      (fun ha => HA w F S hF hS hW i a b hab hia hib hk hN S2 e g t t' hg hgT hgP hrel hgc hK hM
        ⟨hn, ha⟩)
      (fun hx => HX w F S hF hS hW i a b hab hia hib hk hN S2 e g t t' hg hgT hgP hrel hgc hK hM
        ⟨hn, hx⟩)

/-- **Conditional** (open: `IsolatedMaskOpenS`): strict separation, three keys, width `≥ 2`. -/
theorem strictSeparation_three_all_of_isolatedS (H : IsolatedMaskOpenS) (k : ℕ) :
    StrictSeparation 3 (2 + k) :=
  strictSeparation_three_all_of_thinS (thinMaskedOpen3S_of_cases H) k

/-- **Conditional** (open: the two corrected sub-cases). -/
theorem strictSeparation_three_all_of_splitS (HA : IsolatedMaskAndOpenS)
    (HX : IsolatedMaskXorOpenS) (k : ℕ) : StrictSeparation 3 (2 + k) :=
  strictSeparation_three_all_of_isolatedS (isolatedMaskOpenS_of_split HA HX) k

/-! ### Generic version over any side hypothesis `P` (k2 lead's `ThinMaskedOpen3P`) -/

/-- `ThinMaskedOpen3P P` with one more hypothesis `Q` on `S2 | t := 0` and `t'`. -/
def ThinMaskedOpen3PWith (P : (w : ℕ) → Finset (BF (3 * (w + 2))) → Prop)
    (Q : ∀ _m : ℕ, Finset (BF _m) → Fin _m → Prop) : Prop :=
  ∀ (w : ℕ) (F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool)
    (S : Finset (BF (3 * (w + 2)))), IsSort F → SL S → (∀ p, IsWire S (fun z => F z p)) →
    ∀ (i a b : Fin 3), a ≠ b → i ≠ a → i ≠ b →
    N (S.image (precomp (upd (pos i 0) false))) + 3 ≤ N S → P w S →
    ∀ (S2 : Finset (BF (3 * (w + 2)))), S2 = S.image (precomp (upd (pos i 0) false)) →
    ∀ (g : BF (3 * (w + 2))) (t t' : Fin (3 * (w + 2))), g ∈ S2 → ¬Triv g →
      ¬Sym2 (pos a 0) (pos b 0) g →
      ((t = pos a 0 ∧ t' = pos b 0) ∨ (t = pos b 0 ∧ t' = pos a 0)) →
      (∀ c, Triv (precomp (upd t c) g) ∨ ∃ h ∈ S2, ¬Triv h ∧ Sym2 (pos a 0) (pos b 0) h ∧
        norm (precomp (upd t c) h) = norm (precomp (upd t c) g)) →
      (KSet S2 (pos a 0) (pos b 0) g).card = 3 →
      Mask.Masked t' false (S2.image (precomp (upd t false))) →
      Q _ (S2.image (precomp (upd t false))) t' →
      N ((S2.image (precomp (upd (pos a 0) false))).image (precomp (upd (pos b 0) false))) + 5
        ≤ N S2

/-- **OPEN (isolated mask, side hypothesis `P`).** -/
def IsolatedMaskOpenP (P : (w : ℕ) → Finset (BF (3 * (w + 2))) → Prop) : Prop :=
  ThinMaskedOpen3PWith P (fun m S t' => ¬Mask.TwoKill t' false S)

/-- The split for any side hypothesis `P`: only the isolated case remains. -/
theorem thinMaskedOpen3P_of_cases {P : (w : ℕ) → Finset (BF (3 * (w + 2))) → Prop}
    (H : IsolatedMaskOpenP P) : ThinMaskedOpen3P P := by
  intro w F S hF hS hW i a b hab hia hib hk hP S2 e g t t' hg hgT hgP hrel hgc hK hM
  by_cases hT : Mask.TwoKill t' false (S2.image (precomp (upd t false)))
  · exact thinMaskedOpen3_twoKill w F S hF hS hW i a b hab hia hib hk S2 e g t t' hg hgT hgP hrel
      hgc hK hM hT
  · exact H w F S hF hS hW i a b hab hia hib hk hP S2 e g t t' hg hgT hgP hrel hgc hK hM hT

/-- **OPEN (isolated mask, small families).** The weakest open statement: only families with
`NoKill4`, `w ≥ 1` and `N S < 8 (w + 2) - 4`. -/
def IsolatedMaskSmall : Prop := IsolatedMaskOpenP SmallP

/-- **Conditional** (open: `IsolatedMaskSmall` only): strict separation, three keys, width `≥ 2`. -/
theorem strictSeparation_three_all_of_isolatedSmall (H : IsolatedMaskSmall) (k : ℕ) :
    StrictSeparation 3 (2 + k) :=
  strictSeparation_three_all_of_small (thinMaskedOpen3P_of_cases H) k


/-- **OPEN, AND-type isolated sub-case (side hypothesis `P`).** -/
def IsolatedMaskAndOpenP (P : (w : ℕ) → Finset (BF (3 * (w + 2))) → Prop) : Prop :=
  ThinMaskedOpen3PWith P (fun m S t' => ¬Mask.TwoKill t' false S ∧ MaskedOp AndType t' false S)

/-- **OPEN, XOR-type isolated sub-case (side hypothesis `P`).** -/
def IsolatedMaskXorOpenP (P : (w : ℕ) → Finset (BF (3 * (w + 2))) → Prop) : Prop :=
  ThinMaskedOpen3PWith P (fun m S t' => ¬Mask.TwoKill t' false S ∧ MaskedOp XorType t' false S)

theorem isolatedMaskOpenP_of_split {P : (w : ℕ) → Finset (BF (3 * (w + 2))) → Prop}
    (HA : IsolatedMaskAndOpenP P) (HX : IsolatedMaskXorOpenP P) : IsolatedMaskOpenP P :=
  fun w F S hF hS hW i a b hab hia hib hk hP S2 e g t t' hg hgT hgP hrel hgc hK hM hn =>
    (masked_split hM).elim
      (fun ha => HA w F S hF hS hW i a b hab hia hib hk hP S2 e g t t' hg hgT hgP hrel hgc hK hM
        ⟨hn, ha⟩)
      (fun hx => HX w F S hF hS hW i a b hab hia hib hk hP S2 e g t t' hg hgT hgP hrel hgc hK hM
        ⟨hn, hx⟩)

/-- **Conditional** (open: the two small-family sub-cases). -/
theorem strictSeparation_three_all_of_splitSmall (HA : IsolatedMaskAndOpenP SmallP)
    (HX : IsolatedMaskXorOpenP SmallP) (k : ℕ) : StrictSeparation 3 (2 + k) :=
  strictSeparation_three_all_of_isolatedSmall (isolatedMaskOpenP_of_split HA HX) k

end SortVsCheck
