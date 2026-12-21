module

public import SortVsCheck.CircuitLayer

/-!
# Interior pair: a fixed pair choice for `DegSix`

`InteriorSix`: in every derivation of a two-key sorter family of width `w + 2 ≥ 3`, the tie at
the interior pair `j = 1` (to `0`, or to `1` via the dual family) makes at least six gates
`LocalDegen`. Machine data: the interior pair gives 7 in all 1915 optimal width-3 families,
at least 6 on all 4413 width-3 circuits held, and 7 or 8 at every interior pair of the repo
circuits of widths 3–8.

`InteriorSix` implies `DegSix` with the fixed choice `j = 1`, hence `TwoKeyPairSixFrom1` and
three-key separation.

**REFUTED (on computable tables).** `CircTest.astraInterior_tables` (AstraInterior.lean,
kernel `decide`) exhibits a 36-gate width-3 sorter with distinct classes and only 4 locally
degenerate gates (`degCount`) at the middle pair under either tie. Its exact class loss there is
11 and 12. The Lean bridge from `degCount` to `LocalDegen` over `Der` is not yet formal, so the
refutation of the `Prop` below is not stated as a Lean theorem. Kept for reference, do not use.

`InteriorSixExact` replaced it: the same fixed pair, counted by exact class loss (`N` drop).
It is `TwoKeyPairSixFrom1` with `j = 1` fixed. **Also REFUTED on tables:**
`CircTest.astraExact_tables` (AstraExact.lean): a 128-gate width-3 sorter with exact loss 5 at the
middle pair under both ties (transfer from tables to `N` by hand). Kept for reference; do not use.
-/

@[expose] public section
namespace SortVsCheck
open scoped Classical
open Theta

/-- **REFUTED on tables** (see module doc). The interior tie `j = 1` gives six locally
degenerate gates. -/
def InteriorSix : Prop :=
  ∀ w : ℕ, 1 ≤ w → ∀ S : Finset (BF (2 * (w + 2))), SL S →
    (∀ p, IsWire S (fun z => sort2 (w + 2) z p)) →
    ∀ (k : ℕ) (g : ℕ → BF (2 * (w + 2))) (op : ℕ → Bool → Bool → Bool) (U V : ℕ → BF (2 * (w + 2))),
      Der S k g op U V →
    ∀ (k' : ℕ) (g' : ℕ → BF (2 * (w + 2))) (op' : ℕ → Bool → Bool → Bool)
      (U' V' : ℕ → BF (2 * (w + 2))), Der (S.image dual) k' g' op' U' V' →
      (∃ I : Finset ℕ, 6 ≤ I.card ∧ ∀ i ∈ I, i < k ∧ LocalDegen (1 : Fin (w + 2)) g U V i) ∨
        (∃ I : Finset ℕ, 6 ≤ I.card ∧ ∀ i ∈ I, i < k' ∧ LocalDegen (1 : Fin (w + 2)) g' U' V' i)

theorem degSix_of_interiorSix (H : InteriorSix) : DegSix := by
  intro w hw S hS hW k g op U V D k' g' op' U' V' D'
  exact ⟨1, H w hw S hS hW k g op U V D k' g' op' U' V' D'⟩

theorem pairSix_of_interiorSix (H : InteriorSix) : TwoKeyPairSixFrom1 :=
  degSix_imp_pairSix (degSix_of_interiorSix H)

theorem strictSeparation_three_of_interiorSix (H : InteriorSix) {W : ℕ} (hW : 1 ≤ W) :
    StrictSeparation 3 W :=
  strictSeparation_three_of_degSix (degSix_of_interiorSix H) hW

/-- **REFUTED on tables** (see module doc). The interior tie `j = 1` loses six classes (exact loss, non-local merges included). -/
def InteriorSixExact : Prop :=
  ∀ w : ℕ, 1 ≤ w → ∀ S : Finset (BF (2 * (w + 2))), SL S →
    (∀ p, IsWire S (fun z => sort2 (w + 2) z p)) →
    N (S.image (precomp (embAt w 1))) + 6 ≤ N S ∨
      N ((S.image dual).image (precomp (embAt w 1))) + 6 ≤ N S

theorem pairSix_of_interiorSixExact (H : InteriorSixExact) : TwoKeyPairSixFrom1 :=
  fun w hw S hS hW => ⟨1, H w hw S hS hW⟩

theorem strictSeparation_three_of_interiorSixExact (H : InteriorSixExact) {W : ℕ} (hW : 1 ≤ W) :
    StrictSeparation 3 W :=
  strictSeparation_three_of_pairSix (pairSix_of_interiorSixExact H) hW

end SortVsCheck

#print axioms SortVsCheck.degSix_of_interiorSix
#print axioms SortVsCheck.strictSeparation_three_of_interiorSix
#print axioms SortVsCheck.strictSeparation_three_of_interiorSixExact
