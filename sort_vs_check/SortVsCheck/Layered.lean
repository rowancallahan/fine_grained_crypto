module

public import SortVsCheck.ManyKey
public import SortVsCheck.OneBitBetter
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Level restrictions: every bit level of a sorter carries `3 * n - 3` classes

For a bit level `j` let `ρ_j = levelEmb n w j` be the restriction that sets every bit of every
other level to `0` and keeps the `n` level-`j` bits. Under `ρ_j` a sorter of `n` keys of `w` bits
computes, on its level-`j` outputs, the `n` thresholds of the `n` free bits. Hence, for `n ≥ 3`:

* `level_classes`: a straight-line family containing the outputs of a sorter has at least
  `3 * n - 3` non-trivial classes after `ρ_j`, **for every level `j`** (not only the last one);
* `level_gates`: in a circuit, at least `3 * n - 3` gates are non-trivial under `ρ_j`;
* `layered_overlap`: `(3 * n - 3) * w ≤ ∑ g, levelMult g`, where `levelMult g` is the number of
  levels `j` at which gate `g` is non-trivial under `ρ_j`;
* `layered_of_separated`: if no gate is non-trivial under two different `ρ_j` then
  `(3 * n - 3) * w ≤ size`.

**Where the argument stops.** The unconditional bound `(3 * n - 3) * w - small ≤ size` would
follow from a bound on the overlap `∑ g, (levelMult g - 1)`. No such bound follows from the
counting alone: with `u_i = x_i ∨ y_i` (`x` at level `j`, `y` at level `j'`), every gate of a
circuit computing functions of `u_1 … u_n` is non-trivial under both `ρ_j` and `ρ_j'`, while the
`u_i` are trivial under both. So `layered_overlap` is not a size bound, and
`layered_of_separated` is a bound for a restricted class of circuits only. The unconditional
bound in this project remains `2 * n * w + n - 4` (`many_key_lower_bound`).
No theorem here has the form `c * n * w ≤ size` with `c > 2` without the separation hypothesis.
-/

@[expose] public section

namespace SortVsCheck

open Cslib.Circuits

open scoped Classical

/-- The key whose only possibly non-zero bit is bit `j`, with value `b`. -/
def levelKey {w : ℕ} (j : Fin w) (b : Bool) : Fin w → Bool := fun j' => decide (j' = j) && b

/-- The input whose `t`-th key has bit `j` equal to `y t` and all other bits `0`. -/
def levelEmb (n w : ℕ) (j : Fin w) (y : Fin n → Bool) : Fin (n * w) → Bool :=
  ofKeys fun t => levelKey j (y t)

theorem levelEmb_atom (n w : ℕ) (j : Fin w) (p : Fin (n * w)) :
    Atom (fun y => levelEmb n w j y p) := by
  obtain ⟨i, j', rfl⟩ := pos_surjective p
  by_cases hj : j' = j
  · exact Or.inr ⟨i, by funext y; simp [levelEmb, levelKey, hj]⟩
  · exact Or.inl ⟨false, by funext y; simp [levelEmb, levelKey, hj]⟩

theorem val_levelKey_lt_one {w : ℕ} (j : Fin w) (b : Bool) :
    val (levelKey j b) < 1 ↔ b = false := by
  cases b
  · have : val (levelKey j false) = 0 := val_eq_zero (by intro j'; simp [levelKey])
    simp [this]
  · have : 0 < val (levelKey j true) := val_pos (j := j) (by simp [levelKey])
    simp; omega

/-- The output of a sorting function on an input with one-bit keys embedded at level `j`. -/
theorem IsSort.eval_level {n w : ℕ} {F : (Fin (n * w) → Bool) → Fin (n * w) → Bool}
    (h : IsSort F) (j : Fin w) (y : Fin n → Bool) (i : Fin n) (j' : Fin w) :
    F (levelEmb n w j y) (pos i j') = (decide (j' = j) && decide (n ≤ i + weight y)) := by
  have hr := rank_lemma (h (levelEmb n w j y)).1 (h (levelEmb n w j y)).2 1 i
  obtain ⟨π, hπ⟩ := (h (levelEmb n w j y)).1
  have hk : key (F (levelEmb n w j y)) i = levelKey j (y (π i)) := by
    rw [hπ]; simp [levelEmb]
  have hc := card_false_eq y
  rw [hk] at hr
  simp only [levelEmb, key_ofKeys, val_levelKey_lt_one] at hr
  have he : F (levelEmb n w j y) (pos i j') = levelKey j (y (π i)) j' := congrFun hk j'
  rw [he]
  unfold levelKey
  by_cases hj : j' = j
  · simp only [hj, decide_true, Bool.true_and]
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    constructor
    · intro ht
      have : ¬ ((i : ℕ) < (Finset.univ.filter fun t : Fin n => y t = false).card) :=
        fun hlt => by have := hr.2 hlt; simp [ht] at this
      omega
    · intro hle
      by_contra ht
      have := hr.1 (by simpa using ht)
      omega
  · simp [hj]

/-- **Every level carries `3 * n - 3` classes.** After setting all bits outside level `j` to `0`,
a straight-line family containing the outputs of a sorter of `n ≥ 3` keys still has `3 * n - 3`
non-trivial classes. -/
theorem level_classes {n w : ℕ} (hn : 3 ≤ n) {F : (Fin (n * w) → Bool) → Fin (n * w) → Bool}
    (hF : IsSort F) {S : Finset (BF (n * w))} (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => F z p)) (j : Fin w) :
    3 * n - 3 ≤ N (S.image (precomp (levelEmb n w j))) := by
  refine sl_bound_better n hn _ (sl_cmp _ (levelEmb_atom n w j) hS) ?_
  intro k hk1 hkn
  have e : thr n k = precomp (levelEmb n w j) (fun z => F z (pos ⟨n - k, by omega⟩ j)) := by
    funext y
    change _ = F (levelEmb n w j y) (pos ⟨n - k, by omega⟩ j)
    rw [hF.eval_level j y ⟨n - k, by omega⟩ j]
    simp only [thr, decide_true, Bool.true_and]
    have := weight_le y
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    omega
  rw [e]
  exact isWire_cmp _ (levelEmb_atom n w j) (hW _)

/-! ### Circuits -/

universe v

variable {σ : Signature.{v}}

/-- The gates of `C` that are non-trivial under the level-`j` restriction. -/
noncomputable def levelGates (I : Interpretation σ Bool) {n w : ℕ}
    (C : Circuit σ (n * w) (n * w)) (j : Fin w) : Finset (Fin C.size) :=
  Finset.univ.filter fun g => ¬Triv (precomp (levelEmb n w j) (C.program.gateFunction I g))

/-- The number of levels at which gate `g` is non-trivial under the level restriction. -/
noncomputable def levelMult (I : Interpretation σ Bool) {n w : ℕ}
    (C : Circuit σ (n * w) (n * w)) (g : Fin C.size) : ℕ :=
  (Finset.univ.filter fun j : Fin w => g ∈ levelGates I C j).card

/-- **At every level, `3 * n - 3` gates are non-trivial under the level restriction.** -/
theorem level_gates (I : Interpretation σ Bool) (n w : ℕ) (hn : 3 ≤ n)
    (C : Circuit σ (n * w) (n * w)) (hC : C.FanInAtMost 2) (h : Sorts I C) (j : Fin w) :
    3 * n - 3 ≤ (levelGates I C j).card := by
  have hb := level_classes hn (F := C.eval I) h (sl_gateSet C.program I hC)
    (fun p => isWire_wireFunction _ _ _) j
  refine hb.trans ?_
  have sub : (((gateSet C.program I).image (precomp (levelEmb n w j))).image norm).filter
      (fun f => ¬Triv f) ⊆ (levelGates I C j).image
        (fun g => norm (precomp (levelEmb n w j) (C.program.gateFunction I g))) := by
    intro f hf
    simp only [gateSet, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hf
    obtain ⟨⟨_, ⟨_, ⟨g, rfl⟩, rfl⟩, rfl⟩, hT⟩ := hf
    refine Finset.mem_image.2 ⟨g, ?_, rfl⟩
    simp only [levelGates, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun hT' => hT (triv_norm.2 hT')
  exact (Finset.card_le_card sub).trans Finset.card_image_le

/-- **Overlap form.** Counting each gate once per level at which it is non-trivial under the
level restriction gives `(3 * n - 3) * w`. -/
theorem layered_overlap (I : Interpretation σ Bool) (n w : ℕ) (hn : 3 ≤ n)
    (C : Circuit σ (n * w) (n * w)) (hC : C.FanInAtMost 2) (h : Sorts I C) :
    (3 * n - 3) * w ≤ ∑ g : Fin C.size, levelMult I C g := by
  have h1 : ∑ _j : Fin w, (3 * n - 3) ≤ ∑ j : Fin w, (levelGates I C j).card :=
    Finset.sum_le_sum fun j _ => level_gates I n w hn C hC h j
  have h2 : ∑ j : Fin w, (levelGates I C j).card = ∑ g : Fin C.size, levelMult I C g := by
    have e1 : ∀ j : Fin w, (levelGates I C j).card =
        ∑ g : Fin C.size, if g ∈ levelGates I C j then 1 else 0 := by
      intro j; simp
    have e2 : ∀ g : Fin C.size, levelMult I C g =
        ∑ j : Fin w, if g ∈ levelGates I C j then 1 else 0 := by
      intro g; simp [levelMult]
    simp only [e1, e2]
    exact Finset.sum_comm
  rw [← h2]
  simpa [Nat.mul_comm] using h1

/-- **Level-separated circuits.** If no gate is non-trivial under two different level
restrictions, a sorter of `n ≥ 3` keys of `w` bits has at least `(3 * n - 3) * w` gates. -/
theorem layered_of_separated (I : Interpretation σ Bool) (n w : ℕ) (hn : 3 ≤ n)
    (C : Circuit σ (n * w) (n * w)) (hC : C.FanInAtMost 2) (h : Sorts I C)
    (hsep : ∀ g : Fin C.size, levelMult I C g ≤ 1) : (3 * n - 3) * w ≤ C.size := by
  have h1 := layered_overlap I n w hn C hC h
  have h2 : ∑ g : Fin C.size, levelMult I C g ≤ ∑ _g : Fin C.size, 1 :=
    Finset.sum_le_sum fun g _ => hsep g
  simpa using h1.trans h2

/-- `B₂` version of `layered_of_separated`. -/
theorem layered_of_separated_B2 (n w : ℕ) (hn : 3 ≤ n)
    (C : Circuit (fullSignature 2 Bool) (n * w) (n * w)) (h : Sorts B2 C)
    (hsep : ∀ g : Fin C.size, levelMult B2 C g ≤ 1) : (3 * n - 3) * w ≤ C.size :=
  layered_of_separated B2 n w hn C (fanInAtMost_two_full C.program) h hsep

/-- `B₂` version of `layered_overlap`. -/
theorem layered_overlap_B2 (n w : ℕ) (hn : 3 ≤ n)
    (C : Circuit (fullSignature 2 Bool) (n * w) (n * w)) (h : Sorts B2 C) :
    (3 * n - 3) * w ≤ ∑ g : Fin C.size, levelMult B2 C g :=
  layered_overlap B2 n w hn C (fanInAtMost_two_full C.program) h

end SortVsCheck
