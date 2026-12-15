module

public import SortVsCheck.Nand.TwoKeyNand

/-!
# NAND, two keys: how many members depend on BOTH keys

`Both f`: `f` depends on key `0` and on key `1` (changing only the bits of one key can change `f`).
`NFB S` counts the members of `S` depending on both keys. Every positive literal and constant is
not `Both`, so `NFB ≤ NF`.

Peeling the top bit pair kills three both-key members per layer: the outputs `x ∧ y`, `x ∨ y` and a
non-constant input `u` of the AND output gate (a single-key `u ≥ ¬(x ∧ y)` would be constant `1`).
The other two members killed in `nf_step` (an input of the OR gate, the first non-symmetric reader)
can be single-key: the minimal 1-bit NAND sorter has `¬a₀`, `¬b₀`.
So `NFB ≥ 3w` (`twoKeyNFB_all`), `nand_sorter_two_both`.
-/

@[expose] public section

namespace SortVsCheck.Nand.TwoKey
open Cslib.Circuits SortVsCheck

open scoped Classical

/-- `f` depends on key `i`: two inputs agreeing outside key `i` with different values. -/
def DepKey {v : ℕ} (f : BF (2 * v)) (i : Fin 2) : Prop :=
  ∃ z z' : Fin (2 * v) → Bool, (∀ k j, k ≠ i → z (pos k j) = z' (pos k j)) ∧ f z ≠ f z'

/-- `f` depends on both keys. -/
def Both {v : ℕ} (f : BF (2 * v)) : Prop := DepKey f 0 ∧ DepKey f 1

/-- Members depending on both keys. -/
noncomputable def NFB {v : ℕ} (S : Finset (BF (2 * v))) : ℕ := (S.filter Both).card

theorem not_both_atom {v : ℕ} {f : BF (2 * v)} (h : Atom f) : ¬Both f := by
  rintro ⟨⟨z, z', hz, hne⟩, ⟨y, y', hy, hne'⟩⟩
  rcases h with ⟨b, rfl⟩ | ⟨p, rfl⟩
  · exact hne rfl
  · obtain ⟨k, j, rfl⟩ := pos_surjective p
    fin_cases k
    · exact hne' (hy 0 j (by decide))
    · exact hne (hz 1 j (by decide))

theorem NFB_le_NF {v : ℕ} (S : Finset (BF (2 * v))) : NFB S ≤ NF S :=
  Finset.card_le_card fun f hf =>
    Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hf).1, fun ha => not_both_atom ha (Finset.mem_filter.1 hf).2⟩

theorem dep_emb0 {w : ℕ} {f : BF (2 * (w + 1))} {i : Fin 2}
    (h : DepKey (precomp (emb0 w) f) i) : DepKey f i := by
  obtain ⟨z, z', hz, hne⟩ := h
  refine ⟨emb0 w z, emb0 w z', ?_, hne⟩
  intro k j hk
  cases j using Fin.cases with
  | zero => simp
  | succ j => simp [hz k j hk]

theorem NFB_image_add {w : ℕ} {S D : Finset (BF (2 * (w + 1)))} (hDS : D ⊆ S)
    (hD : ∀ d ∈ D, Both d ∧ Atom (precomp (emb0 w) d)) :
    NFB (S.image (precomp (emb0 w))) + D.card ≤ NFB S := by
  have hsub : (S.image (precomp (emb0 w))).filter Both ⊆
      ((S.filter Both) \ D).image (precomp (emb0 w)) := by
    intro f' hf'
    obtain ⟨hmem, hb⟩ := Finset.mem_filter.1 hf'
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hmem
    refine Finset.mem_image.2 ⟨f, ?_, rfl⟩
    refine Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨hf, ⟨dep_emb0 hb.1, dep_emb0 hb.2⟩⟩, ?_⟩
    exact fun hfD => not_both_atom (hD f hfD).2 hb
  have hDf : D ⊆ S.filter Both := fun d hd => Finset.mem_filter.2 ⟨hDS hd, (hD d hd).1⟩
  have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_sdiff_of_subset hDf] at h1
  unfold NFB
  have := Finset.card_le_card hDf
  omega

section Top

variable {w : ℕ}

theorem both_and : Both (fun z : Fin (2 * (w + 1)) → Bool => z (pos 0 0) && z (pos 1 0)) := by
  have hne : (pos 0 0 : Fin (2 * (w + 1))) ≠ pos 1 0 := xy_ne
  constructor
  · refine ⟨fun p => decide (p = pos 1 0), fun p => decide (p = pos 1 0 ∨ p = pos 0 0), ?_, ?_⟩
    · intro k j hk
      have : k = 1 := by revert hk; fin_cases k <;> simp
      subst this
      simp [pos_eq_iff]
    · simp [hne, hne.symm]
  · refine ⟨fun p => decide (p = pos 0 0), fun p => decide (p = pos 0 0 ∨ p = pos 1 0), ?_, ?_⟩
    · intro k j hk
      have : k = 0 := by revert hk; fin_cases k <;> simp
      subst this
      simp [pos_eq_iff]
    · simp [hne, hne.symm]

theorem both_or : Both (fun z : Fin (2 * (w + 1)) → Bool => z (pos 0 0) || z (pos 1 0)) := by
  have hne : (pos 0 0 : Fin (2 * (w + 1))) ≠ pos 1 0 := xy_ne
  constructor
  · refine ⟨fun _ => false, fun p => decide (p = pos 0 0), ?_, ?_⟩
    · intro k j hk
      have : k = 1 := by revert hk; fin_cases k <;> simp
      subst this
      simp [pos_eq_iff]
    · simp
  · refine ⟨fun _ => false, fun p => decide (p = pos 1 0), ?_, ?_⟩
    · intro k j hk
      have : k = 0 := by revert hk; fin_cases k <;> simp
      subst this
      simp [pos_eq_iff]
    · simp

/-- A non-constant function that is `true` whenever the top bits differ depends on both keys. -/
theorem both_of_off {u : BF (2 * (w + 1))}
    (hon : ∀ z : Fin (2 * (w + 1)) → Bool, z (pos 0 0) ≠ z (pos 1 0) → u z = true)
    (hnc : ¬∃ b, u = fun _ => b) : Both u := by
  have hne : (pos 0 0 : Fin (2 * (w + 1))) ≠ pos 1 0 := xy_ne
  have key : ∀ z : Fin (2 * (w + 1)) → Bool, u z = true ∨
      (∃ z', (∀ k j, k ≠ 0 → z (pos k j) = z' (pos k j)) ∧ u z ≠ u z') := by
    intro z
    by_cases h : u z = true
    · exact Or.inl h
    · right
      refine ⟨Function.update z (pos 0 0) (!z (pos 1 0)), ?_, ?_⟩
      · intro k j hk
        have : k = 1 := by revert hk; fin_cases k <;> simp
        subst this
        rw [Function.update_of_ne]
        simp [pos_eq_iff]
      · have h1 := hon (Function.update z (pos 0 0) (!z (pos 1 0))) (by
          rw [Function.update_self, Function.update_of_ne hne.symm]
          cases z (pos 1 0) <;> simp)
        rw [h1]; simpa using h
  have key1 : ∀ z : Fin (2 * (w + 1)) → Bool, u z = true ∨
      (∃ z', (∀ k j, k ≠ 1 → z (pos k j) = z' (pos k j)) ∧ u z ≠ u z') := by
    intro z
    by_cases h : u z = true
    · exact Or.inl h
    · right
      refine ⟨Function.update z (pos 1 0) (!z (pos 0 0)), ?_, ?_⟩
      · intro k j hk
        have : k = 0 := by revert hk; fin_cases k <;> simp
        subst this
        rw [Function.update_of_ne]
        simp [pos_eq_iff]
      · have h1 := hon (Function.update z (pos 1 0) (!z (pos 0 0))) (by
          rw [Function.update_self, Function.update_of_ne hne]
          cases z (pos 0 0) <;> simp)
        rw [h1]; simpa using h
  constructor
  · by_contra hc
    apply hnc
    refine ⟨true, funext fun z => ?_⟩
    rcases key z with h | ⟨z', hz', hne'⟩
    · exact h
    · exact absurd ⟨z, z', hz', hne'⟩ hc
  · by_contra hc
    apply hnc
    refine ⟨true, funext fun z => ?_⟩
    rcases key1 z with h | ⟨z', hz', hne'⟩
    · exact h
    · exact absurd ⟨z, z', hz', hne'⟩ hc

end Top

/-- Three both-key members from the top-bit data: outputs and a non-constant AND-gate input. -/
theorem three_both {w : ℕ} {S : Finset (BF (2 * (w + 1)))} (hS : NSL S)
    (hW : ∀ p, IsWire S (fun z => sort2 (w + 1) z p)) :
    ∃ u : BF (2 * (w + 1)), u ∈ S ∧ Both u ∧ u (fun _ => false) = true ∧
      (∀ z : Fin (2 * (w + 1)) → Bool, z (pos 0 0) = false → z (pos 1 0) = false → u z = true) ∧
      (fun z : Fin (2 * (w + 1)) → Bool => z (pos 0 0) && z (pos 1 0)) ∈ S ∧
      (fun z : Fin (2 * (w + 1)) → Bool => z (pos 0 0) || z (pos 1 0)) ∈ S := by
  obtain ⟨hA, hO, r, s, p, q, hr, hs, hp, hq, er, ep⟩ := top_gates hS hW
  obtain ⟨u, hu, hnc⟩ := rs_nonconst xy_ne er ep
  have hon : ∀ z : Fin (2 * (w + 1)) → Bool, z (pos 0 0) ≠ z (pos 1 0) → u z = true := by
    intro z hz
    rcases hu with rfl | rfl
    · exact (rs_off xy_ne er ep z hz).1
    · exact (rs_off xy_ne er ep z hz).2
  have hz0 : ∀ z : Fin (2 * (w + 1)) → Bool, z (pos 0 0) = false → z (pos 1 0) = false →
      u z = true := by
    intro z hx hy
    have := all_zero xy_ne er ep z hx hy
    rcases hu with rfl | rfl
    · exact this.1
    · exact this.2.1
  have wu : IsWire S u := by rcases hu with rfl | rfl <;> assumption
  have v₁ : u (fun _ => false) = true := hz0 _ rfl rfl
  obtain ⟨m, -⟩ := mem_of_wire wu v₁ hnc
  exact ⟨u, m, both_of_off hon hnc, v₁, hz0, hA, hO⟩

theorem three_card {w : ℕ} {u : BF (2 * (w + 1))} (v₁ : u (fun _ => false) = true) :
    ({fun z : Fin (2 * (w + 1)) → Bool => z (pos 0 0) && z (pos 1 0),
      fun z => z (pos 0 0) || z (pos 1 0), u} : Finset (BF (2 * (w + 1)))).card = 3 := by
  have hne1 : (fun z : Fin (2 * (w + 1)) → Bool => z (pos 0 0) && z (pos 1 0)) ≠
      fun z => z (pos 0 0) || z (pos 1 0) := by
    intro h; have := congrFun h (fun p => decide (p = pos 0 0)); simp [xy_ne.symm] at this
  have hA : (fun z : Fin (2 * (w + 1)) → Bool => z (pos 0 0) && z (pos 1 0)) ≠ u :=
    fun h => by rw [← h] at v₁; simp at v₁
  have hO : (fun z : Fin (2 * (w + 1)) → Bool => z (pos 0 0) || z (pos 1 0)) ≠ u :=
    fun h => by rw [← h] at v₁; simp at v₁
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simpa using hO
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne1, hA⟩

/-- Base: a NAND family containing the two-key outputs on one bit has three both-key members. -/
theorem nfb_base {S : Finset (BF (2 * (0 + 1)))} (hS : NSL S)
    (hW : ∀ p, IsWire S (fun z => sort2 (0 + 1) z p)) : 3 ≤ NFB S := by
  obtain ⟨u, mu, bu, v₁, -, hA, hO⟩ := three_both hS hW
  have hD : ({fun z : Fin (2 * (0 + 1)) → Bool => z (pos 0 0) && z (pos 1 0),
      fun z => z (pos 0 0) || z (pos 1 0), u} : Finset (BF (2 * (0 + 1)))) ⊆ S.filter Both := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl
    · exact Finset.mem_filter.2 ⟨hA, both_and⟩
    · exact Finset.mem_filter.2 ⟨hO, both_or⟩
    · exact Finset.mem_filter.2 ⟨mu, bu⟩
  have := Finset.card_le_card hD
  rw [three_card v₁] at this
  exact this

/-- Step: peeling a top bit pair kills three both-key members. -/
theorem nfb_step {w : ℕ} {S : Finset (BF (2 * (w + 2)))} (hS : NSL S)
    (hW : ∀ p, IsWire S (fun z => sort2 (w + 2) z p)) :
    NFB (S.image (precomp (emb0 (w + 1)))) + 3 ≤ NFB S := by
  obtain ⟨u, mu, bu, v₁, hz0, hA, hO⟩ := three_both (w := w + 1) hS hW
  have iu : Atom (precomp (emb0 (w + 1)) u) :=
    Or.inl ⟨true, funext fun z => hz0 _ (emb0_zero _ _ _) (emb0_zero _ _ _)⟩
  have iA : Atom (precomp (emb0 (w + 1)) (fun z : Fin (2 * (w + 2)) → Bool =>
      z (pos 0 0) && z (pos 1 0))) :=
    Or.inl ⟨false, funext fun z => by simp [precomp]⟩
  have iO : Atom (precomp (emb0 (w + 1)) (fun z : Fin (2 * (w + 2)) → Bool =>
      z (pos 0 0) || z (pos 1 0))) :=
    Or.inl ⟨false, funext fun z => by simp [precomp]⟩
  have hD : ({fun z : Fin (2 * (w + 2)) → Bool => z (pos 0 0) && z (pos 1 0),
      fun z => z (pos 0 0) || z (pos 1 0), u} : Finset (BF (2 * (w + 2)))) ⊆ S := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl
    · exact hA
    · exact hO
    · exact mu
  have := NFB_image_add hD (by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl
    · exact ⟨both_and, iA⟩
    · exact ⟨both_or, iO⟩
    · exact ⟨bu, iu⟩)
  rw [three_card v₁] at this
  exact this

/-- Every NAND family containing the two-key outputs on `w` bits has at least `B` both-key
members. -/
def TwoKeyNFB (w B : ℕ) : Prop :=
  ∀ S : Finset (BF (2 * w)), NSL S → (∀ p, IsWire S (fun z => sort2 w z p)) → B ≤ NFB S

theorem twoKeyNFB_succ {w B : ℕ} (h : TwoKeyNFB (w + 1) B) : TwoKeyNFB (w + 2) (B + 3) := by
  intro S hS hW
  have h3 := nfb_step hS hW
  have ih := h (S.image (precomp (emb0 (w + 1)))) (nsl_cmp _ (emb0_atom (w + 1)) hS) (by
    intro p
    obtain ⟨i, j, rfl⟩ := pos_surjective p
    have e : (fun z => sort2 (w + 1) z (pos i j)) =
        precomp (emb0 (w + 1)) (fun z => sort2 (w + 2) z (pos i j.succ)) := by
      funext z; exact (sort2_emb0 (w + 1) z i j).symm
    rw [e]
    exact isWire_cmp _ (emb0_atom (w + 1)) (hW _))
  omega

theorem twoKeyNFB_all : ∀ w : ℕ, TwoKeyNFB (w + 1) (3 * (w + 1))
  | 0 => fun _ hS hW => nfb_base hS hW
  | w + 1 => by
    have := twoKeyNFB_succ (twoKeyNFB_all w)
    rwa [show 3 * (w + 1) + 3 = 3 * (w + 1 + 1) by ring] at this

/-- **NAND sorters of two `w`-bit keys have at least `3w` gates computing distinct functions that
depend on both keys** (`w ≥ 1`). -/
theorem nand_sorter_two_both {w : ℕ} (hw : 1 ≤ w)
    (C : Circuit nandSig (2 * w) (2 * w)) (hC : Sorts nandI C) : 3 * w ≤ C.size := by
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  have hb := twoKeyNFB_all v (gateSet C.program nandI) (nsl_gateSet C.program) (by
    intro p
    have e : (fun z => sort2 (v + 1) z p) = C.program.wireFunction nandI (C.outputs p) := by
      funext z
      rw [← hC.eval_eq_sort2 z]
      rfl
    rw [e]
    exact isWire_wireFunction _ _ _)
  have hc : (gateSet C.program nandI).card ≤ C.size := by
    simpa [gateSet] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin C.size)))
      (f := fun j => C.program.gateFunction nandI j))
  have := (Finset.card_filter_le (gateSet C.program nandI) Both).trans hc
  unfold NFB at hb
  omega

end SortVsCheck.Nand.TwoKey
