import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.Basic
import OAIMin.LinearAlgebra.MatrixExponent.Lookup.Scan
import OAIMin.LinearAlgebra.MatrixExponent.Tagged.Array
import OAIMin.LinearAlgebra.MatrixExponent.Install.Weight
import OAIMin.LinearAlgebra.MatrixExponent.Control.Address

section
/-! # Occurrence ranks in a finite sequence -/

namespace OAI.LinearAlgebra.MatrixExponent.Control
open Finset

variable {n : ℕ}
variable {A : Type}
variable [DecidableEq A]

/-- Count occurrences at earlier positions, or in the whole sequence for `none`. -/
def histogram (x : Fin n → A) (z : A) (j : Option (Fin n)) : ℕ :=
  (univ.filter fun i => x i = z ∧ ∀ k, j = some k → i < k).card

def rank (x : Fin n → A) (i : Fin n) : ℕ := histogram x (x i) (some i)

variable (x : Fin n → A)

theorem histogram_some (z : A) (j : Fin n) :
    histogram x z (some j) = (univ.filter fun i => x i = z ∧ i < j).card := by
  simp [histogram]

theorem histogram_none (z : A) :
    histogram x z none = (univ.filter fun i => x i = z).card := by
  simp [histogram]

theorem histogram_le (z : A) (j : Option (Fin n)) : histogram x z j ≤ n := by
  unfold histogram
  exact (card_filter_le ..).trans_eq (card_fin n)

theorem rank_lt (i : Fin n) : rank x i < histogram x (x i) none := by
  rw [rank, histogram_some, histogram_none]
  apply card_lt_card
  apply ssubset_iff_subset_ne.mpr
  refine ⟨?_, ?_⟩
  · intro j hj
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2.1⟩
  · intro he
    have := congrArg (i ∈ ·) he
    simp at this

theorem rank_mono {i j : Fin n} (he : x i = x j) (h : i < j) : rank x i < rank x j := by
  rw [rank, rank, histogram_some, histogram_some, he]
  apply card_lt_card
  apply ssubset_iff_subset_ne.mpr
  refine ⟨?_, ?_⟩
  · intro l hl
    obtain ⟨_, hz, hi⟩ := mem_filter.mp hl
    exact mem_filter.mpr ⟨mem_univ _, hz, hi.trans h⟩
  · intro hh
    have := congrArg (i ∈ ·) hh
    simp [h, he] at this

theorem rank_injective : Function.Injective (fun i => (x i, rank x i)) := by
  intro i j he
  obtain ⟨hz, hr⟩ := Prod.mk.inj he
  rcases lt_trichotomy i j with hij | hij | hij
  · exact ((rank_mono x hz hij).ne hr).elim
  · exact hij
  · exact ((rank_mono x hz.symm hij).ne hr.symm).elim

theorem rank_range (z : A) (r : ℕ) :
    (∃ i, x i = z ∧ rank x i = r) ↔ r < histogram x z none := by
  let S := univ.filter (fun i => x i = z)
  have hi : Set.InjOn (rank x) ↑S := by
    intro i h₁ j h₂ h
    exact rank_injective x (Prod.ext ((mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm) h)
  have he : S.image (rank x) = range (histogram x z none) := by
    apply eq_of_subset_of_card_le
    · rintro k hk
      obtain ⟨i, hz, rfl⟩ := mem_image.mp hk
      exact mem_range.mpr ((mem_filter.mp hz).2 ▸ rank_lt x i)
    · rw [card_range, card_image_of_injOn hi, histogram_none]
  simpa [S] using congrArg (r ∈ ·) he

end OAI.LinearAlgebra.MatrixExponent.Control
end

section
/-!
# Binary prefix counts

At each bit, keep the old count and send the updated one to the next
position. Only that counter is connected between two blocks.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Control

private def run (t : ℕ) :
    (h : ℕ) → Val (.pair (word t) (tree h .bit)) → Val (.pair (tree h (word t)) (word t))
  | 0, x => (x.1, if x.2 then Lookup.inc t x.1 else x.1)
  | h + 1, x =>
    let l := run t h (x.1, x.2.1)
    let r := run t h (l.2, x.2.2)
    ((l.1, r.1), r.2)

private theorem run_net (F : Type) [Field F] (t h : ℕ) :
    DNet F (.pair (word t) (tree h .bit)) (.pair (tree h (word t)) (word t))
      (run t h) (2 ^ h * (200 * (1 + t))) := by
  induction h with
  | zero =>
    have a := DNet.fst F (word t) .bit
    have b := DNet.snd F (word t) .bit
    have next := (((a.comp (Lookup.inc_net F t)).pair a).pair b).comp (selectWord F t)
    exact (a.pair next).mono (by simp only [pow_zero, one_mul, wd_word, wd]; omega)
  | succ h ih =>
    rw [pow_succ, mul_two, add_mul]
    exact ((ih.plug ih).pre (.assoc' _ _ _)).post (.assoc' _ _ _)

private def counts (t k : ℕ) : List Bool → List (Val (word t))
  | [] => []
  | b::bs => Lookup.bits t k :: counts t (k + b.toNat) bs

private theorem counts_append (t k : ℕ) (xs ys : List Bool) :
    counts t k (xs ++ ys) = counts t k xs ++ counts t (k + xs.count true) ys := by
  induction xs generalizing k with
  | nil => simp [counts]
  | cons b xs ih => cases b <;> simp [counts, ih, Nat.add_left_comm, Nat.add_comm]

private theorem run_eq (t h k : ℕ) (x : Val (tree h .bit)) :
    flatten h (run t h (Lookup.bits t k, x)).1 = counts t k (flatten h x) ∧
    (run t h (Lookup.bits t k, x)).2 = Lookup.bits t (k + (flatten h x).count true) := by
  induction h generalizing k with
  | zero =>
    cases x <;> simp [flatten, counts, run, Lookup.bits, Function.iterate_succ_apply']
  | succ h ih =>
    simp only [run, flatten, counts_append, List.count_append, (ih _ x.1).1, (ih _ x.1).2,
      (ih _ x.2).1, (ih _ x.2).2, Nat.add_assoc, and_self]

private theorem histogram_succ {n : ℕ} (x : Fin (n + 1) → Bool) (i : Fin n) :
    histogram x true (some i.succ) = (x 0).toNat + histogram (fun j => x j.succ) true (some i) := by
  rw [histogram_some, histogram_some, Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  cases x 0 <;> simp

private theorem counts_ofFn {n : ℕ} (x : Fin n → Bool) (t k : ℕ) :
    counts t k (List.ofFn x) =
      List.ofFn (fun i => Lookup.bits t (k + histogram x true (some i))) ∧
    (List.ofFn x).count true = histogram x true none := by
  induction n generalizing k with
  | zero => simp [counts, histogram_none]
  | succ n ih =>
    obtain ⟨h, he⟩ := ih (fun i => x i.succ) (k + (x 0).toNat)
    have hz : histogram x true (some 0) = 0 := by simp [histogram_some]
    constructor
    · rw [List.ofFn_succ, List.ofFn_succ, counts, h]
      simp only [hz, Nat.add_zero, histogram_succ, Nat.add_assoc]
    · rw [List.ofFn_succ, List.count_cons, he, histogram_none, histogram_none,
        Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
      cases x 0 <;> simp [add_comm]

def bitPrefix (h : ℕ) (x : Val (tree h .bit)) :
    Val (.pair (tree h (word (h + 1))) (word (h + 1))) :=
  run (h + 1) h (Lookup.zero _, x)

theorem prefix_net (F : Type) [Field F] (h : ℕ) :
    DNet F (tree h .bit) (.pair (tree h (word (h + 1))) (word (h + 1)))
      (bitPrefix h) (500 * 2 ^ h * (h + 1)) := by
  have init := ((Lookup.const_net F (word (h + 1)) (Lookup.zero _)).par (DNet.id F (tree h .bit))).pre
    ((Rewire.unit' _).comp (.swap _ _))
  apply (init.comp (run_net F (h + 1) h)).mono
  simp only [wd_tree, wd, wd_word]
  have hh := Nat.one_le_pow h 2 (by decide)
  nlinarith [Nat.mul_le_mul_right h hh]

theorem prefix_eq (h : ℕ) (x : Val (tree h .bit)) (r : Fin (2 ^ h) → Bool)
    (he : List.ofFn r = flatten h x) :
    flatten h (bitPrefix h x).1 = List.ofFn (fun i => Lookup.bits (h + 1) (histogram r true (some i))) ∧
    (bitPrefix h x).2 = Lookup.bits (h + 1) (histogram r true none) := by
  have hh := run_eq (h + 1) h 0 x
  obtain ⟨ha, hb⟩ := counts_ofFn r (h + 1) 0
  rw [← he, ha, hb] at hh
  simpa only [Nat.zero_add, bitPrefix, Lookup.bits, Function.iterate_zero_apply] using hh

theorem equal_net (F : Type) [Field F] (a : Wire) (z : Val a) :
    DNet F a .bit (fun y => decide (y = z)) (10 * wd a + 1) := by
  obtain ⟨e, he, hi⟩ := Rewire.exists_of_width (wd_word (wd a)).symm
  have h := ((DNet.id F a).par (Lookup.const_net F a z)).pre (.unit' _)
  have cmp := h.comp ((Lookup.eq_net F (wd a)).pre (he.par he))
  simpa only [hi.eq_iff] using cmp.mono (n := 10 * wd a + 1) (by omega)

def bitLayout {h : ℕ} (L : Layout .bit (tree h .bit) (Fin (2 ^ h))) :
    Fin (2 ^ h) ≃ slots (tree h .bit) :=
  (Equiv.prodUnique _ Unit).symm.trans L.positions

private def outputs {a : Wire} {h : ℕ} (L : Layout a (tree h a) (Fin (2 ^ h))) :
    Option (Fin (2 ^ h)) × slots a ≃ slots (.pair (tree h a) a) :=
  ((Equiv.optionEquivSumPUnit _).prodCongr (.refl _)).trans
    ((Equiv.sumProdDistrib _ Unit _).trans (L.positions.sumCongr (Equiv.uniqueProd _ Unit)))

theorem prefix_bnet (F : Type) [Field F] (h : ℕ) :
    Install.BNet F (fun (x : Fin (2 ^ h) → Bool) (p : Option (Fin (2 ^ h)) × slots (word (h + 1))) =>
      bits (word (h + 1)) (Lookup.bits (h + 1) (histogram x true p.1)) p.2)
      (1000 * 2 ^ h * (h + 1)) := by
  obtain ⟨L, hL⟩ := Layout.exists_tree .bit h
  obtain ⟨P, hP⟩ := Layout.exists_tree (word (h + 1)) h
  apply Install.BNet.of_layout (bitLayout L) (outputs P)
  convert (prefix_net F h).mono (n := 1000 * 2 ^ h * (h + 1)) (by gcongr; decide) using 1
  funext x
  apply (bits _).injective
  rw [Equiv.apply_symm_apply]
  obtain ⟨hs, hn⟩ := prefix_eq h x (L.read x) (hL _)
  have hs' := List.ofFn_injective ((hP _).trans hs)
  funext z
  obtain ⟨⟨i, k⟩, rfl⟩ := (outputs P).surjective z
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  change bits (word (h + 1)) (Lookup.bits (h + 1) (histogram (L.read x) true i)) k = _
  cases i with
  | none => rw [← hn]; rfl
  | some i =>
    have hp := congrFun hs' i
    rw [← hp, Layout.read, Equiv.apply_symm_apply]
    rfl

end OAI.LinearAlgebra.MatrixExponent.Control
end

section
/-!
# Selecting positions by occurrence rank

Dividing a little-endian count by a power of two discards leading wires.
A comparison with a constant selects the required bucket.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Control

end OAI.LinearAlgebra.MatrixExponent.Control
end
