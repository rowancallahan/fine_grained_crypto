module

public import SortVsCheck.SeedFree

/-!
# Tying any bit pair of a two-key sorter

Tying bit `j` of both keys to the same constant leaves exactly the two-key sorter of one width
less on the remaining bits (equal bits at the same position do not affect the comparison).
`embAt w j` inserts a `0` at position `j` of both keys (`embAt w 0 = emb0 (w + 1)`).

* `embAt_atom`: it is an atom-style substitution, so `sl_cmp` applies.
* `sort2_embAt`, `sort2_embAt_wires`: the sorter wires off position `j` restrict to the narrower
  sorter's wires.
* `TwoKeyPairSixFrom1`: the top-six step with the tied position `j` chosen by the adversary.
  It follows from `TwoKeyTopSixFrom1` (`j = 0`) and still separates three keys.

The open premise appears only as a hypothesis.
-/

@[expose] public section
namespace SortVsCheck
open scoped Classical

/-- `val` of a cons. -/
theorem val_cons_fun {n : ℕ} (x : Bool) (t : Fin n → Bool) :
    val (Fin.cons (α := fun _ => Bool) x t : Fin (n + 1) → Bool) = x.toNat * 2 ^ n + val t := by
  rw [val_cons]; simp

/-- Inserting the same bit at the same position in two bit strings preserves `≤` of `val`. -/
theorem val_insertNth_le (c : Bool) :
    ∀ (n : ℕ) (j : Fin (n + 1)) (a b : Fin n → Bool),
      val (Fin.insertNth j c a) ≤ val (Fin.insertNth j c b) ↔ val a ≤ val b
  | 0, j, a, b => by
    have : a = b := funext fun i => i.elim0
    subst this; simp
  | n + 1, j, a, b => by
    obtain ⟨a0, a', rfl⟩ : ∃ x t, a = Fin.cons x t := ⟨a 0, Fin.tail a, (Fin.cons_self_tail a).symm⟩
    obtain ⟨b0, b', rfl⟩ : ∃ x t, b = Fin.cons x t := ⟨b 0, Fin.tail b, (Fin.cons_self_tail b).symm⟩
    cases j using Fin.cases with
    | zero =>
      simp only [Fin.insertNth_zero']
      simp only [val_cons_fun]
      omega
    | succ j' =>
      rw [Fin.insertNth_succ_cons, Fin.insertNth_succ_cons, val_cons_fun, val_cons_fun,
        val_cons_fun, val_cons_fun]
      have ih := val_insertNth_le c n j' a' b'
      have h1 := val_lt (Fin.insertNth j' c a')
      have h2 := val_lt (Fin.insertNth j' c b')
      have h3 := val_lt a'
      have h4 := val_lt b'
      rw [pow_succ] at h1 h2 ⊢
      cases a0 <;> cases b0 <;> simp only [Bool.toNat_true, Bool.toNat_false] <;> omega

/-- Insert the bit `c` at position `j` of both keys. -/
def embIns (m : ℕ) (c : Bool) (j : Fin (m + 1)) (z : Fin (2 * m) → Bool) :
    Fin (2 * (m + 1)) → Bool :=
  ofKeys fun i => Fin.insertNth j c (key z i)

/-- Insert a `0` bit at position `j` of both keys of width `w + 1`, giving width `w + 2`. -/
def embAt (w : ℕ) (j : Fin (w + 2)) (z : Fin (2 * (w + 1)) → Bool) : Fin (2 * (w + 2)) → Bool :=
  embIns (w + 1) false j z

@[simp] theorem embIns_same (m : ℕ) (c : Bool) (j : Fin (m + 1)) (z : Fin (2 * m) → Bool)
    (i : Fin 2) : embIns m c j z (pos i j) = c := by
  simp [embIns]

@[simp] theorem embIns_succAbove (m : ℕ) (c : Bool) (j : Fin (m + 1)) (z : Fin (2 * m) → Bool)
    (i : Fin 2) (k : Fin m) : embIns m c j z (pos i (j.succAbove k)) = z (pos i k) := by
  simp [embIns, key]

theorem embIns_atom (m : ℕ) (c : Bool) (j : Fin (m + 1)) (p : Fin (2 * (m + 1))) :
    Atom (fun z => embIns m c j z p) := by
  obtain ⟨i, k, rfl⟩ := pos_surjective p
  cases k using Fin.succAboveCases j with
  | x => exact Or.inl ⟨c, by funext z; simp⟩
  | p k => exact Or.inr ⟨pos i k, by funext z; simp⟩

theorem embAt_atom (w : ℕ) (j : Fin (w + 2)) (p : Fin (2 * (w + 2))) :
    Atom (fun z => embAt w j z p) := embIns_atom (w + 1) false j p

theorem embAt_zero (w : ℕ) : embAt w 0 = emb0 (w + 1) := by
  funext z
  apply ext_of_key
  intro i
  simp [embAt, embIns, emb0, Fin.insertNth_zero']

theorem val_key_embIns (m : ℕ) (c : Bool) (j : Fin (m + 1)) (z : Fin (2 * m) → Bool) (i : Fin 2) :
    key (embIns m c j z) i = Fin.insertNth j c (key z i) := by
  simp [embIns]

theorem embIns_le_iff (m : ℕ) (c : Bool) (j : Fin (m + 1)) (z : Fin (2 * m) → Bool) :
    val (key (embIns m c j z) 0) ≤ val (key (embIns m c j z) 1) ↔
      val (key z 0) ≤ val (key z 1) := by
  rw [val_key_embIns, val_key_embIns]
  exact val_insertNth_le c m j _ _

theorem sort2_embIns (m : ℕ) (c : Bool) (j : Fin (m + 1)) (z : Fin (2 * m) → Bool) (i : Fin 2)
    (k : Fin m) :
    sort2 (m + 1) (embIns m c j z) (pos i (j.succAbove k)) = sort2 m z (pos i k) := by
  rcases le_or_gt (val (key z 0)) (val (key z 1)) with h | h
  · rw [sort2_of_le h, sort2_of_le ((embIns_le_iff m c j z).2 h), embIns_succAbove]
  · have h' : val (key (embIns m c j z) 1) < val (key (embIns m c j z) 0) := by
      by_contra hc
      exact absurd ((embIns_le_iff m c j z).1 (not_lt.1 hc)) (not_le.2 h)
    rw [sort2_of_gt h, sort2_of_gt h', embIns_succAbove]

/-- The sorter on the remaining bits: off position `j`, `sort2` of the width-`w+2` tied input is
`sort2` of width `w + 1`. -/
theorem sort2_embAt (w : ℕ) (j : Fin (w + 2)) (z : Fin (2 * (w + 1)) → Bool) (i : Fin 2)
    (k : Fin (w + 1)) :
    sort2 (w + 2) (embAt w j z) (pos i (j.succAbove k)) = sort2 (w + 1) z (pos i k) :=
  sort2_embIns (w + 1) false j z i k

theorem sort2_embAt_wires {w : ℕ} (j : Fin (w + 2)) {S : Finset (BF (2 * (w + 2)))}
    (hW : ∀ p, IsWire S (fun z => sort2 (w + 2) z p)) :
    ∀ p, IsWire (S.image (precomp (embAt w j))) (fun z => sort2 (w + 1) z p) := by
  intro p
  obtain ⟨i, k, rfl⟩ := pos_surjective p
  have e : (fun z => sort2 (w + 1) z (pos i k)) =
      precomp (embAt w j) (fun z => sort2 (w + 2) z (pos i (j.succAbove k))) := by
    funext z; exact (sort2_embAt w j z i k).symm
  rw [e]
  exact isWire_cmp _ (embAt_atom w j) (hW _)

/-- **REFUTED (table level):** `CircTest.astraFive_tables` (AstraFive.lean) is a 224-gate width-3 sorter losing exactly five classes under all six ties; the transfer from tables to `N` is by hand. Kept for reference; do not use. 

The top-six step with the tied position `j` chosen by the adversary (tie at `0` on the
family, tie at `1` on the dual family). -/
def TwoKeyPairSixFrom1 : Prop :=
  ∀ w : ℕ, 1 ≤ w → ∀ S : Finset (BF (2 * (w + 2))), SL S →
    (∀ p, IsWire S (fun z => sort2 (w + 2) z p)) →
    ∃ j : Fin (w + 2),
      N (S.image (precomp (embAt w j))) + 6 ≤ N S ∨
        N ((S.image dual).image (precomp (embAt w j))) + 6 ≤ N S

theorem twoKeyPairSix_of_topSix (H : TwoKeyTopSixFrom1) : TwoKeyPairSixFrom1 := by
  intro w hw S hS hW
  refine ⟨0, ?_⟩
  rw [embAt_zero]
  exact H w hw S hS hW

/-- One step, under a pair-tie hypothesis valid at `w`. -/
theorem twoKeyN_six_step_pair {w B : ℕ}
    (H : ∀ S : Finset (BF (2 * (w + 2))), SL S →
      (∀ p, IsWire S (fun z => sort2 (w + 2) z p)) →
      ∃ j : Fin (w + 2), N (S.image (precomp (embAt w j))) + 6 ≤ N S ∨
        N ((S.image dual).image (precomp (embAt w j))) + 6 ≤ N S)
    (h : TwoKeyN (w + 1) B) : TwoKeyN (w + 2) (B + 6) := by
  intro S hS hW
  obtain ⟨j, h0 | h1⟩ := H S hS hW
  · have := h _ (sl_cmp _ (embAt_atom w j) hS) (sort2_embAt_wires j hW)
    omega
  · have := h _ (sl_cmp _ (embAt_atom w j) (sl_dual hS))
      (sort2_embAt_wires j (sort2_dual_wires hW))
    omega

theorem sortFamBound_two_of_seed_pair {w₀ B : ℕ}
    (H : ∀ w, w₀ ≤ w → ∀ S : Finset (BF (2 * (w + 2))), SL S →
      (∀ p, IsWire S (fun z => sort2 (w + 2) z p)) →
      ∃ j : Fin (w + 2), N (S.image (precomp (embAt w j))) + 6 ≤ N S ∨
        N ((S.image dual).image (precomp (embAt w j))) + 6 ≤ N S)
    (hs : SortFamBound 2 (w₀ + 1) B) :
    ∀ k, SortFamBound 2 (w₀ + 1 + k) (B + 6 * k)
  | 0 => by simpa using hs
  | k + 1 => by
    have ih := twoKeyN_iff.mp (sortFamBound_two_of_seed_pair H hs k)
    have := twoKeyN_six_step_pair (w := w₀ + k) (H (w₀ + k) (by omega))
      (by rwa [show w₀ + k + 1 = w₀ + 1 + k by omega])
    rw [show w₀ + k + 2 = w₀ + 1 + (k + 1) by omega,
      show B + 6 * k + 6 = B + 6 * (k + 1) by omega] at this
    exact twoKeyN_iff.mpr this

/-- **Three keys from the any-pair top-six step alone.** -/
theorem strictSeparation_three_of_pairSix (H : TwoKeyPairSixFrom1) {W : ℕ} (hW : 1 ≤ W) :
    StrictSeparation 3 W := by
  rcases Nat.lt_or_ge W 5 with h | h
  · exact strictSeparation_three_le_four hW (by omega)
  · refine strictSeparation_three_of_sixMinusFour (fun m hm => ?_) (by omega : 4 ≤ W)
    have := sortFamBound_two_of_seed_pair (w₀ := 1) (fun w hw => H w hw)
      (sortFamBound_two_4w (by omega : 2 ≤ 1 + 1)) (m - 2)
    rw [show 1 + 1 + (m - 2) = m by omega] at this
    exact sortFamBound_mono this (by omega)

theorem strictSeparation_three_of_topSix_via_pair (H : TwoKeyTopSixFrom1) {W : ℕ} (hW : 1 ≤ W) :
    StrictSeparation 3 W := strictSeparation_three_of_pairSix (twoKeyPairSix_of_topSix H) hW

end SortVsCheck

#print axioms SortVsCheck.sort2_embAt_wires
#print axioms SortVsCheck.twoKeyPairSix_of_topSix
#print axioms SortVsCheck.strictSeparation_three_of_pairSix
