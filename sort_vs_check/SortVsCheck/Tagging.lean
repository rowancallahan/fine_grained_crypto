module

public import SortVsCheck.Relative
public import SortVsCheck.Nand.TwoKeyNand

/-!
# Tagging: a sorter on `w + t` bits computes the sorting permutation of `w`-bit keys

Run a sorter of `n` keys of `w + t` bits on inputs `(key_i, τ i)`: the key's data in the high
bits, an index tag `τ i` in the low `t` bits, with `τ` strictly increasing. Then output position
`srank x i` (the stable rank of key `i`: the number of keys before it, ties broken by index)
carries exactly the tagged key `i` (`tagged_out`); in particular its tag bits are `τ i`
(`tagged_tag`). So the output tags list the sorting permutation.

The restriction is the substitution `tagIn τ`, which maps every input to an input or a constant.
Hence in any straight-line family (`B₂`: `SL`; NAND: `NSL`) containing the sorter's outputs, the
restricted family contains the permutation outputs (`perm_wire`, `perm_wire_nand`) and has no
more non-trivial members (`N_cmp_le`, `NF_le_of_image`): no extra gates. So
`SORT(n, w + t) ≥ PERM(n, w)` in both bases, where `PERM` counts families containing the
functions `x ↦ τ (σ_x⁻¹ p) c`.
-/

@[expose] public section

namespace SortVsCheck
namespace Tagging

open Cslib.Circuits

open scoped Classical

/-- Key `j` precedes key `i` in the stable order (smaller value, or equal value and smaller
index). -/
def Before {n w : ℕ} (x : Fin (n * w) → Bool) (j i : Fin n) : Prop :=
  val (key x j) < val (key x i) ∨ (val (key x j) = val (key x i) ∧ j < i)

/-- Stable rank of key `i`. -/
noncomputable def srank {n w : ℕ} (x : Fin (n * w) → Bool) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun j => Before x j i).card

theorem srank_lt {n w : ℕ} (x : Fin (n * w) → Bool) (i : Fin n) : srank x i < n := by
  have h : (Finset.univ.filter fun j => Before x j i) ⊂ Finset.univ := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun e => ?_⟩
    have h1 : i ∈ Finset.univ.filter fun j => Before x j i := by rw [e]; exact Finset.mem_univ i
    have h2 := (Finset.mem_filter.1 h1).2
    simp [Before] at h2
  have := Finset.card_lt_card h
  simpa [srank] using this

theorem lex_lt (A B a b T : ℕ) (ha : a < T) (hb : b < T) :
    A * T + a < B * T + b ↔ A < B ∨ (A = B ∧ a < b) := by
  constructor
  · intro h
    rcases lt_trichotomy A B with h1 | rfl | h1
    · exact Or.inl h1
    · exact Or.inr ⟨rfl, by omega⟩
    · exfalso
      have : (B + 1) * T ≤ A * T := Nat.mul_le_mul_right T h1
      nlinarith
  · rintro (h | ⟨rfl, h⟩)
    · have : (A + 1) * T ≤ B * T := Nat.mul_le_mul_right T h
      nlinarith
    · omega

theorem tval_lt_iff {n w t : ℕ} (τ : Fin n → Fin t → Bool)
    (hτ : ∀ i j : Fin n, i < j → val (τ i) < val (τ j)) (x : Fin (n * w) → Bool) (i j : Fin n) :
    val (key (tagIn τ x) j) < val (key (tagIn τ x) i) ↔ Before x j i := by
  rw [key_tagIn, key_tagIn, val_append, val_append,
    lex_lt _ _ _ _ _ (val_lt (τ j)) (val_lt (τ i))]
  unfold Before
  have : val (τ j) < val (τ i) ↔ j < i := by
    constructor
    · intro h
      rcases lt_trichotomy j i with h1 | rfl | h1
      · exact h1
      · omega
      · have := hτ i j h1; omega
    · exact hτ j i
  rw [this]

/-- **Tagging.** Output position `srank x i` of a sorter run on tagged keys holds tagged key `i`. -/
theorem tagged_out {n w t : ℕ} {F : (Fin (n * (w + t)) → Bool) → Fin (n * (w + t)) → Bool}
    (hF : IsSort F) (τ : Fin n → Fin t → Bool)
    (hτ : ∀ i j : Fin n, i < j → val (τ i) < val (τ j)) (x : Fin (n * w) → Bool) (i : Fin n) :
    key (F (tagIn τ x)) ⟨srank x i, srank_lt x i⟩ = key (tagIn τ x) i := by
  obtain ⟨π, hπ⟩ := (hF (tagIn τ x)).1
  have hs := (hF (tagIn τ x)).2
  let V : Fin n → ℕ := fun j => val (key (tagIn τ x) j)
  have htot : ∀ a b, a ≠ b → V a < V b ∨ V b < V a := by
    intro a b hab
    rcases lt_trichotomy (val (key x a)) (val (key x b)) with h | h | h
    · exact Or.inl ((tval_lt_iff τ hτ x b a).2 (Or.inl h))
    · rcases lt_or_gt_of_ne hab with h2 | h2
      · exact Or.inl ((tval_lt_iff τ hτ x b a).2 (Or.inr ⟨h, h2⟩))
      · exact Or.inr ((tval_lt_iff τ hτ x a b).2 (Or.inr ⟨h.symm, h2⟩))
    · exact Or.inr ((tval_lt_iff τ hτ x a b).2 (Or.inl h))
  have hVinj : ∀ a b, V a = V b → a = b := by
    intro a b h
    by_contra hab
    rcases htot a b hab with h1 | h1 <;> omega
  -- outputs are strictly increasing
  have hout : ∀ p, val (key (F (tagIn τ x)) p) = V (π p) := fun p => by rw [hπ p]
  have hmono : ∀ p q : Fin n, p < q ↔ V (π p) < V (π q) := by
    intro p q
    constructor
    · intro hpq
      have h1 := hs p q hpq.le
      rw [hout, hout] at h1
      rcases lt_or_eq_of_le h1 with h2 | h2
      · exact h2
      · exact absurd (π.injective (hVinj _ _ h2)) (ne_of_lt hpq)
    · intro h
      by_contra hpq
      have h1 := hs q p (not_lt.1 hpq)
      rw [hout, hout] at h1
      omega
  set p := π.symm i with hp
  have hpi : π p = i := by simp [hp]
  have hrank : srank x i = p.val := by
    have e1 : (Finset.univ.filter fun j => Before x j i) =
        (Finset.univ.filter fun q => q < p).map π.toEmbedding := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.coe_toEmbedding]
      constructor
      · intro hj
        refine ⟨π.symm j, ?_, by simp⟩
        rw [hmono, Equiv.apply_symm_apply, hpi]
        exact (tval_lt_iff τ hτ x i j).2 hj
      · rintro ⟨q, hq, rfl⟩
        rw [hmono, hpi] at hq
        exact (tval_lt_iff τ hτ x i (π q)).1 hq
    unfold srank
    rw [e1, Finset.card_map]
    have : (Finset.univ.filter fun q : Fin n => q < p) = Finset.Iio p := by
      ext q; simp
    rw [this, Fin.card_Iio]
  have e : (⟨srank x i, srank_lt x i⟩ : Fin n) = p := Fin.ext hrank
  rw [e]
  have := hπ p
  rw [this, hpi]

/-- The tag bits at output position `srank x i` are those of key `i`. -/
theorem tagged_tag {n w t : ℕ} {F : (Fin (n * (w + t)) → Bool) → Fin (n * (w + t)) → Bool}
    (hF : IsSort F) (τ : Fin n → Fin t → Bool)
    (hτ : ∀ i j : Fin n, i < j → val (τ i) < val (τ j)) (x : Fin (n * w) → Bool) (i : Fin n)
    (c : Fin t) :
    F (tagIn τ x) (pos ⟨srank x i, srank_lt x i⟩ (Fin.natAdd w c)) = τ i c := by
  have := congrFun (tagged_out hF τ hτ x i) (Fin.natAdd w c)
  change F (tagIn τ x) (pos _ (Fin.natAdd w c)) = tagIn τ x (pos i (Fin.natAdd w c)) at this
  rw [this, tagIn_tag]

/-! ### No extra gates: the permutation outputs are wires of the restricted family -/

/-- `B₂`: the restricted family is straight-line, contains the permutation outputs, and has no
more non-trivial classes. -/
theorem perm_wire {n w t : ℕ} {F : (Fin (n * (w + t)) → Bool) → Fin (n * (w + t)) → Bool}
    (τ : Fin n → Fin t → Bool) {S : Finset (BF (n * (w + t)))} (hS : SL S)
    (hW : ∀ q, IsWire S (fun z => F z q)) :
    SL (S.image (precomp (tagIn τ))) ∧
    (∀ (p : Fin n) (c : Fin t), IsWire (S.image (precomp (tagIn τ)))
      (fun x => F (tagIn τ x) (pos p (Fin.natAdd w c)))) ∧
    N (S.image (precomp (tagIn τ))) ≤ N S :=
  ⟨sl_cmp _ (tagIn_atom τ) hS, fun _ _ => isWire_cmp _ (tagIn_atom τ) (hW _),
    N_cmp_le _ (tagIn_atom τ) S⟩

theorem NF_le_of_image {n m : ℕ} (e : (Fin n → Bool) → (Fin m → Bool))
    (he : ∀ p, Atom (fun y => e y p)) (S : Finset (BF m)) :
    Nand.TwoKey.NF (S.image (precomp e)) ≤ Nand.TwoKey.NF S := by
  have := Nand.TwoKey.NF_image_add e he (D := ∅) (Finset.empty_subset S) (by simp)
  simpa using this

/-- NAND: the same, with the NAND count `NF`. -/
theorem perm_wire_nand {n w t : ℕ}
    {F : (Fin (n * (w + t)) → Bool) → Fin (n * (w + t)) → Bool}
    (τ : Fin n → Fin t → Bool) {S : Finset (BF (n * (w + t)))} (hS : Nand.TwoKey.NSL S)
    (hW : ∀ q, IsWire S (fun z => F z q)) :
    Nand.TwoKey.NSL (S.image (precomp (tagIn τ))) ∧
    (∀ (p : Fin n) (c : Fin t), IsWire (S.image (precomp (tagIn τ)))
      (fun x => F (tagIn τ x) (pos p (Fin.natAdd w c)))) ∧
    Nand.TwoKey.NF (S.image (precomp (tagIn τ))) ≤ Nand.TwoKey.NF S :=
  ⟨Nand.TwoKey.nsl_cmp _ (tagIn_atom τ) hS, fun _ _ => isWire_cmp _ (tagIn_atom τ) (hW _),
    NF_le_of_image _ (tagIn_atom τ) S⟩

end Tagging
end SortVsCheck
