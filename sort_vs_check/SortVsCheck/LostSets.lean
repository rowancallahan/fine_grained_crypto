module

public import SortVsCheck.SixthSplit

/-!
# Lost sets per level: Disjoint + Survivors ⇒ 6m − 4 (no induction)

For a derivation `D` of a sorter family `S` of width `m = w + 2` and a value `c`, the lost set of
level `j` is `Lost D j c := {i < k | lostGate (embIns (w+1) c j) g i}`; its size is the exact loss
(`der_exact_loss`). Choose values `c : Fin m → Bool` with `c 0 = false` (the top tie at `0`,
which loses `≥ 4` by `step4`).

* `FiveNT`  (OPEN): every non-top level `j` has a value losing `≥ 5`.
* `Disj`    (OPEN): for value choices satisfying the five, the lost sets of distinct non-top levels
            are disjoint, the top is disjoint from levels `≥ 2`, and shares `≤ 1` with level 1.
* `Surv`    (OPEN): for such choices, at least `m − 2` gates are lost at no level.
* Assembly (PROVED): `FiveNT → Disj → Surv → ∀ m ≥ 3, SortFamBound 2 m (6m − 4)`.

`Disj` and `Surv` carry the size hypothesis `N S ≤ 6m − 5` (allowed: the assembly is by
contradiction), so they only have to hold for would-be counterexamples.

**Wording (and why).** The coordinator's D/V pieces, with three choices made explicit:
1. Ties at value 1 are taken *directly* (`embIns … true j`) rather than through the dual family,
   so that all lost sets live in the *same* derivation and can be intersected. `FiveNT` is
   therefore phrased with `embIns`; it is the same claim as `S2` up to the (unformalised) identity
   "tie at 1 on `S` = tie at 0 on `S.image dual`", and it is stated for *all* non-top levels
   including the bottom (PAIR_FIVE is written for interior levels; the bottom case is claimed by
   the coordinator's message and must be checked).
2. The top level uses value `0`, where `≥ 4` is proved (`step4`); no hypothesis is needed there.
3. `Disj` and `Surv` quantify over every value choice satisfying the five (they cannot know which
   value `FiveNT` picks).
-/

@[expose] public section
namespace SortVsCheck
open scoped Classical
open Theta

/-- Lost set of level `j` at value `c` in a derivation with `k` gates. -/
noncomputable def Lost {w k : ℕ} (g : ℕ → BF (2 * (w + 2))) (j : Fin (w + 2)) (c : Bool) :
    Finset ℕ :=
  (Finset.range k).filter (lostGate (embIns (w + 1) c j) g)

theorem embAt_eq_embIns (w : ℕ) (j : Fin (w + 2)) : embAt w j = embIns (w + 1) false j := rfl

/-- Size of a lost set = exact loss. -/
theorem lost_card {w k : ℕ} {S : Finset (BF (2 * (w + 2)))} {g : ℕ → BF (2 * (w + 2))}
    {op : ℕ → Bool → Bool → Bool} {U V : ℕ → BF (2 * (w + 2))} (D : Der S k g op U V)
    (j : Fin (w + 2)) (c : Bool) :
    N (S.image (precomp (embIns (w + 1) c j))) + (Lost (k := k) g j c).card = N S :=
  der_exact_loss _ (embIns_atom (w + 1) c j) D

/-- The five at a level, for a value choice. -/
def FiveAt {w k : ℕ} (g : ℕ → BF (2 * (w + 2))) (c : Fin (w + 2) → Bool) : Prop :=
  c 0 = false ∧ ∀ j : Fin (w + 2), j ≠ 0 → 5 ≤ (Lost (k := k) g j (c j)).card

/-- **OPEN (FiveNT).** Every non-top level has a tie value losing at least five classes. -/
def FiveNT : Prop :=
  ∀ w : ℕ, 1 ≤ w → ∀ S : Finset (BF (2 * (w + 2))), SortFam w S → ∀ j : Fin (w + 2), j ≠ 0 →
    ∃ c : Bool, N (S.image (precomp (embIns (w + 1) c j))) + 5 ≤ N S

/-- **OPEN (Disj).** Disjointness of lost sets across levels, for would-be counterexamples. -/
def Disj : Prop :=
  ∀ w : ℕ, 1 ≤ w → ∀ S : Finset (BF (2 * (w + 2))), SortFam w S → N S + 5 ≤ 6 * (w + 2) →
    ∀ (k : ℕ) (g : ℕ → BF (2 * (w + 2))) (op : ℕ → Bool → Bool → Bool) (U V : ℕ → BF (2 * (w + 2))),
      Der S k g op U V → ∀ c : Fin (w + 2) → Bool, FiveAt (k := k) g c →
      (∀ j j' : Fin (w + 2), j ≠ 0 → j' ≠ 0 → j ≠ j' →
        Disjoint (Lost (k := k) g j (c j)) (Lost (k := k) g j' (c j'))) ∧
      (∀ j : Fin (w + 2), 2 ≤ j.val → Disjoint (Lost (k := k) g 0 false) (Lost (k := k) g j (c j))) ∧
      (Lost (k := k) g 0 false ∩ Lost (k := k) g ⟨1, by omega⟩ (c ⟨1, by omega⟩)).card ≤ 1

/-- **OPEN (Surv).** At least `m − 2` gates are lost at no level, for would-be counterexamples. -/
def Surv : Prop :=
  ∀ w : ℕ, 1 ≤ w → ∀ S : Finset (BF (2 * (w + 2))), SortFam w S → N S + 5 ≤ 6 * (w + 2) →
    ∀ (k : ℕ) (g : ℕ → BF (2 * (w + 2))) (op : ℕ → Bool → Bool → Bool) (U V : ℕ → BF (2 * (w + 2))),
      Der S k g op U V → ∀ c : Fin (w + 2) → Bool, FiveAt (k := k) g c →
      w ≤ ((Finset.range k).filter fun i => ∀ j : Fin (w + 2), i ∉ Lost (k := k) g j (c j)).card

/-- Counting core: the union of the lost sets has at least `5m − 2` elements. -/
theorem union_card {w k : ℕ} (g : ℕ → BF (2 * (w + 2))) (c : Fin (w + 2) → Bool)
    (h0 : c 0 = false) (h4 : 4 ≤ (Lost (k := k) g 0 false).card)
    (h5 : ∀ j : Fin (w + 2), j ≠ 0 → 5 ≤ (Lost (k := k) g j (c j)).card)
    (hd : ∀ j j' : Fin (w + 2), j ≠ 0 → j' ≠ 0 → j ≠ j' →
        Disjoint (Lost (k := k) g j (c j)) (Lost (k := k) g j' (c j')))
    (hd0 : ∀ j : Fin (w + 2), 2 ≤ j.val → Disjoint (Lost (k := k) g 0 false) (Lost (k := k) g j (c j)))
    (h01 : (Lost (k := k) g 0 false ∩ Lost (k := k) g ⟨1, by omega⟩ (c ⟨1, by omega⟩)).card ≤ 1) :
    5 * (w + 1) + 3 ≤ ((Finset.univ : Finset (Fin (w + 2))).biUnion
      fun j => Lost (k := k) g j (c j)).card := by
  set A := Lost (k := k) g 0 false
  set T : Finset (Fin (w + 2)) := Finset.univ.erase 0
  set B := T.biUnion fun j => Lost (k := k) g j (c j)
  have hB : B.card = ∑ j ∈ T, (Lost (k := k) g j (c j)).card := by
    apply Finset.card_biUnion
    intro j hj j' hj' hne
    exact hd j j' (Finset.ne_of_mem_erase hj) (Finset.ne_of_mem_erase hj') hne
  have hBs : 5 * (w + 1) ≤ B.card := by
    rw [hB]
    have : ∑ j ∈ T, 5 ≤ ∑ j ∈ T, (Lost (k := k) g j (c j)).card :=
      Finset.sum_le_sum fun j hj => h5 j (Finset.ne_of_mem_erase hj)
    simpa [T, Finset.card_erase_of_mem, Finset.mem_univ, Finset.card_univ, Fintype.card_fin,
      mul_comm] using this
  have hAB : A ∩ B ⊆ A ∩ Lost (k := k) g ⟨1, by omega⟩ (c ⟨1, by omega⟩) := by
    intro x hx
    obtain ⟨hxA, hxB⟩ := Finset.mem_inter.mp hx
    obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hxB
    have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
    by_cases h1 : j.val = 1
    · have e : j = ⟨1, by omega⟩ := Fin.ext h1
      rw [e] at hxj
      exact Finset.mem_inter.mpr ⟨hxA, hxj⟩
    · have h2 : 2 ≤ j.val := by
        have : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
        omega
      exact absurd hxj (Finset.disjoint_left.mp (hd0 j h2) hxA)
  have hcap : (A ∩ B).card ≤ 1 := (Finset.card_le_card hAB).trans h01
  have hU : (Finset.univ : Finset (Fin (w + 2))).biUnion (fun j => Lost (k := k) g j (c j)) = A ∪ B := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, B, T,
      Finset.mem_erase]
    constructor
    · rintro ⟨j, hj⟩
      by_cases h : j = 0
      · subst h; left; rw [h0] at hj; exact hj
      · right; exact ⟨j, ⟨h, trivial⟩, hj⟩
    · rintro (hx | ⟨j, -, hj⟩)
      · exact ⟨0, by rw [h0]; exact hx⟩
      · exact ⟨j, hj⟩
  rw [hU]
  have := Finset.card_union_add_card_inter A B
  omega

/-- **Assembly.** `FiveNT`, `Disj`, `Surv` give `6m − 4` at every width `m ≥ 3`. -/
theorem lostSets_assembly (h5 : FiveNT) (hd : Disj) (hs : Surv) {w : ℕ} (hw : 1 ≤ w) :
    SortFamBound 2 (w + 2) (6 * (w + 2) - 4) := by
  refine twoKeyN_iff.mpr fun S hS hW => ?_
  by_contra hlt
  have hS' : SortFam w S := ⟨hS, hW⟩
  have hN : N S + 5 ≤ 6 * (w + 2) := by omega
  obtain ⟨k, g, op, U, V, D⟩ := exists_der hS
  -- choose the values
  classical
  let c : Fin (w + 2) → Bool := fun j =>
    if h : j = 0 then false else Classical.choose (h5 w hw S hS' j h)
  have c0 : c 0 = false := by simp [c]
  have hfive : ∀ j : Fin (w + 2), j ≠ 0 → 5 ≤ (Lost (k := k) g j (c j)).card := by
    intro j hj
    have hspec := Classical.choose_spec (h5 w hw S hS' j hj)
    have hcj : c j = Classical.choose (h5 w hw S hS' j hj) := by simp [c, hj]
    have := lost_card D j (c j)
    rw [hcj] at this ⊢
    omega
  have hF : FiveAt (k := k) g c := ⟨c0, hfive⟩
  have h4 : 4 ≤ (Lost (k := k) g 0 false).card := by
    have a := (top_loss_ge_four hS hW).1
    have b := lost_card D 0 false
    rw [← embAt_eq_embIns] at b
    omega
  obtain ⟨d1, d2, d3⟩ := hd w hw S hS' hN k g op U V D c hF
  have hu := union_card g c c0 h4 hfive d1 d2 d3
  have hsv := hs w hw S hS' hN k g op U V D c hF
  set Un := (Finset.univ : Finset (Fin (w + 2))).biUnion fun j => Lost (k := k) g j (c j)
  set Sv := (Finset.range k).filter fun i => ∀ j : Fin (w + 2), i ∉ Lost (k := k) g j (c j)
  have hdisj : Disjoint Un Sv := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hx').2 j hj
  have hsub : Un ∪ Sv ⊆ Finset.range k := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_filter.mp hj).1
    · exact (Finset.mem_filter.mp hx).1
  have hk := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_range] at hk
  have := der_le_N D
  omega

/-- Three-key separation from the three pieces. -/
theorem strictSeparation_three_of_lostSets (h5 : FiveNT) (hd : Disj) (hs : Surv) {W : ℕ}
    (hW : 1 ≤ W) : StrictSeparation 3 W := by
  refine strictSeparation_three_of_twoKeySixMinusFour (fun m hm => ?_) hW
  rcases Nat.lt_or_ge m 3 with h | h
  · obtain rfl : m = 2 := by omega
    exact sortFamBound_mono (sortFamBound_two_4w (le_refl 2)) (by omega)
  · have := lostSets_assembly h5 hd hs (w := m - 2) (by omega)
    rwa [show m - 2 + 2 = m by omega] at this

end SortVsCheck

#print axioms SortVsCheck.lostSets_assembly
#print axioms SortVsCheck.strictSeparation_three_of_lostSets
