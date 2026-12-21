module

public import SortVsCheck.DeepSix

/-!
# Splitting DeepSix: typed five + one carrier

For a derivation `D` of a two-key sorter family of width `w + 2` and a level `j`, a gate `t` is
**typed at `j`** (`TypedAt`) if it is (up to complement) a level-`j` output, a level-`j` output XOR
a level-`j` input literal ("swap"), or reads a level-`j` input literal directly ("reader").

* `TypedFive` (OPEN): at every deep level `j ≥ 2`, the tie at value `0` loses at least five typed
  gates. (Value `1` is covered by applying it to the dual family, itself a sorter family.)
* `Carrier` (OPEN): for derivations of `S` and of `S.image dual`, some deep level `j ≥ 2` loses an
  untyped gate in one of them.
* `deepSix_of_typedFive_carrier` (PROVED): `TypedFive → Carrier → DeepSix`.

Data (`lake exe deepsplit`, exact, 494 held circuits of widths 4–8, `data/core/STATUS_longkeys.md`):
every one of the 2398 deep ties loses `≥ 5` typed gates (minimum exactly 5); every circuit has a
deep tie losing an untyped gate, which in every circuit can be chosen to depend on level `j` and to
become trivial or merge with a class not depending on level `j`. The data use the tie at `1` on
`S` itself, which corresponds to the tie at `0` on `S.image dual` (unformalised identity, as in
`LostSets`).
-/

@[expose] public section
namespace SortVsCheck
open scoped Classical
open Theta

/-- Gate `t` is typed at level `j`: output, swap (output ⊕ literal), or reader of level `j`. -/
def TypedAt {w : ℕ} (j : Fin (w + 2)) (g U V : ℕ → BF (2 * (w + 2))) (t : ℕ) : Prop :=
  (∃ i : Fin 2, norm (g t) = norm (fun z => sort2 (w + 2) z (pos i j))) ∨
  (∃ i i' : Fin 2, norm (g t) = norm (fun z => xor (sort2 (w + 2) z (pos i j)) (z (pos i' j)))) ∨
  (∃ i' : Fin 2, U t = (fun z => z (pos i' j)) ∨ U t = (fun z => !z (pos i' j)) ∨
    V t = (fun z => z (pos i' j)) ∨ V t = (fun z => !z (pos i' j)))

/-- **OPEN (TypedFive).** Every deep tie (value `0`) loses at least five typed gates. -/
def TypedFive : Prop :=
  ∀ w : ℕ, 2 ≤ w → ∀ S : Finset (BF (2 * (w + 2))), SortFam w S →
    ∀ (k : ℕ) (g : ℕ → BF (2 * (w + 2))) (op : ℕ → Bool → Bool → Bool) (U V : ℕ → BF (2 * (w + 2))),
      Der S k g op U V → ∀ j : Fin (w + 2), 2 ≤ j.val →
        ∃ T : Finset ℕ, T ⊆ Lost (k := k) g j false ∧ 5 ≤ T.card ∧ ∀ t ∈ T, TypedAt j g U V t

/-- **OPEN (Carrier).** Some deep tie loses an untyped gate (in `S` or in its dual). -/
def Carrier : Prop :=
  ∀ w : ℕ, 2 ≤ w → ∀ S : Finset (BF (2 * (w + 2))), SortFam w S →
    ∀ (k : ℕ) (g : ℕ → BF (2 * (w + 2))) (op : ℕ → Bool → Bool → Bool) (U V : ℕ → BF (2 * (w + 2))),
      Der S k g op U V →
    ∀ (k' : ℕ) (g' : ℕ → BF (2 * (w + 2))) (op' : ℕ → Bool → Bool → Bool)
      (U' V' : ℕ → BF (2 * (w + 2))), Der (S.image dual) k' g' op' U' V' →
        ∃ j : Fin (w + 2), 2 ≤ j.val ∧
          ((∃ t ∈ Lost (k := k) g j false, ¬ TypedAt j g U V t) ∨
            (∃ t ∈ Lost (k := k') g' j false, ¬ TypedAt j g' U' V' t))

/-- Five typed lost gates plus one untyped lost gate: the tie loses six. -/
theorem six_of_typed_untyped {w k : ℕ} {S : Finset (BF (2 * (w + 2)))} {g : ℕ → BF (2 * (w + 2))}
    {op : ℕ → Bool → Bool → Bool} {U V : ℕ → BF (2 * (w + 2))} (D : Der S k g op U V)
    (j : Fin (w + 2)) {T : Finset ℕ} (hT : T ⊆ Lost (k := k) g j false) (h5 : 5 ≤ T.card)
    (hty : ∀ t ∈ T, TypedAt j g U V t) {t : ℕ} (ht : t ∈ Lost (k := k) g j false)
    (hnt : ¬ TypedAt j g U V t) : N (S.image (precomp (embAt w j))) + 6 ≤ N S := by
  have htT : t ∉ T := fun h => hnt (hty t h)
  have hc := Finset.card_le_card (Finset.insert_subset ht hT)
  rw [Finset.card_insert_of_notMem htT] at hc
  have hl := lost_card D j false
  rw [embAt_eq_embIns]
  omega

/-- **`TypedFive` and `Carrier` give `DeepSix`.** -/
theorem deepSix_of_typedFive_carrier (A : TypedFive) (C : Carrier) : DeepSix := by
  intro w hw S hS
  obtain ⟨k, g, op, U, V, D⟩ := exists_der hS.1
  have hSd : SortFam w (S.image dual) := ⟨sl_dual hS.1, sort2_dual_wires hS.2⟩
  obtain ⟨k', g', op', U', V', D'⟩ := exists_der hSd.1
  obtain ⟨j, hj, ⟨t, ht, hnt⟩ | ⟨t, ht, hnt⟩⟩ := C w hw S hS k g op U V D k' g' op' U' V' D'
  · obtain ⟨T, hT, h5, hty⟩ := A w hw S hS k g op U V D j hj
    exact ⟨j, hj, Or.inl (six_of_typed_untyped D j hT h5 hty ht hnt)⟩
  · obtain ⟨T, hT, h5, hty⟩ := A w hw _ hSd k' g' op' U' V' D' j hj
    have h6 := six_of_typed_untyped D' j hT h5 hty ht hnt
    rw [N_dual] at h6
    exact ⟨j, hj, Or.inr h6⟩

/-- Three-key separation at every width from the split, with the width-4 base. -/
theorem strictSeparation_three_of_typedFive_carrier (A : TypedFive) (C : Carrier)
    (h20 : SortFamBound 2 4 20) {W : ℕ} (hW : 1 ≤ W) : StrictSeparation 3 W :=
  strictSeparation_three_of_deepSix4 (deepSixSmall_of_deepSix (deepSix_of_typedFive_carrier A C))
    h20 hW

end SortVsCheck

#print axioms SortVsCheck.deepSix_of_typedFive_carrier
#print axioms SortVsCheck.strictSeparation_three_of_typedFive_carrier
