module

public import SortVsCheck.LevelAll

/-!
# Private and multi-level classes: the two-key per-level accounting

The counting rule `cnt f j` is abstract; the intended one is `countedAt`.  Classes are the distinct
nontrivial normalized members.
- `privAt cnt S j`: classes counted at level `j` only.
- `multiCl cnt S`: classes counted at two or more levels.

`priv_multi_le`: these sets are disjoint, so `Σ_j |private_j| + |multi| ≤ N S`.

`five_of_I12`: (I1) every level has at least 4 private classes; (I2) the number of non-top
levels with exactly 4 is at most `|multi|`.  Together they give `5W - 1 ≤ N S`.  Both are
OPEN hypotheses (data: `data/core/i12/`).
-/

@[expose] public section
namespace SortVsCheck
open scoped Classical

/-- Distinct nontrivial classes of `S` (up to complement). -/
noncomputable def classes {m : ℕ} (S : Finset (BF m)) : Finset (BF m) :=
  (S.image norm).filter (fun f => ¬Triv f)

theorem card_classes {m : ℕ} (S : Finset (BF m)) : (classes S).card = N S := rfl

/-- Set every bit below level `j` (`j = 0` is the bottom) to `0`. -/
def psiLevel {n W : ℕ} (j : Fin W) (z : Fin (n * W) → Bool) : Fin (n * W) → Bool :=
  ofKeys fun i b => if W - 1 - (j : ℕ) < (b : ℕ) then false else z (pos i b)

/-- `f` depends on some bit of level `j`. -/
def DependsLevel {n W : ℕ} (f : BF (n * W)) (j : Fin W) : Prop :=
  ∃ (i : Fin n) (b : Fin W), (b : ℕ) = W - 1 - (j : ℕ) ∧
    ∃ z, f z ≠ f (Function.update z (pos i b) (!z (pos i b)))

/-- The intended counting rule: after zeroing below level `j`, the class is nontrivial and depends on
level `j`. -/
def countedAt {n W : ℕ} (f : BF (n * W)) (j : Fin W) : Prop :=
  ¬Triv (precomp (psiLevel j) f) ∧ DependsLevel (precomp (psiLevel j) f) j

noncomputable def privAt {m W : ℕ} (cnt : BF m → Fin W → Prop) (S : Finset (BF m)) (j : Fin W) :
    Finset (BF m) :=
  (classes S).filter (fun f => cnt f j ∧ ∀ j', cnt f j' → j' = j)

noncomputable def multiCl {m W : ℕ} (cnt : BF m → Fin W → Prop) (S : Finset (BF m)) :
    Finset (BF m) :=
  (classes S).filter (fun f => ∃ j1 j2, j1 ≠ j2 ∧ cnt f j1 ∧ cnt f j2)

theorem priv_multi_le {m W : ℕ} (cnt : BF m → Fin W → Prop) (S : Finset (BF m)) :
    (∑ j, (privAt cnt S j).card) + (multiCl cnt S).card ≤ N S := by
  rw [← card_classes]
  have hdisj : ∀ a ∈ (Finset.univ : Finset (Fin W)), ∀ b ∈ (Finset.univ : Finset (Fin W)),
      a ≠ b → Disjoint (privAt cnt S a) (privAt cnt S b) := by
    intro a _ b _ hab
    rw [Finset.disjoint_left]
    intro f ha hb
    exact hab ((Finset.mem_filter.mp hb).2.2 a (Finset.mem_filter.mp ha).2.1)
  rw [← Finset.card_biUnion hdisj]
  have hd : Disjoint (Finset.univ.biUnion (privAt cnt S)) (multiCl cnt S) := by
    rw [Finset.disjoint_left]
    intro f hf hm
    obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hf
    obtain ⟨-, j1, j2, h12, c1, c2⟩ := Finset.mem_filter.mp hm
    have := (Finset.mem_filter.mp hj).2.2
    exact h12 ((this j1 c1).trans (this j2 c2).symm)
  rw [← Finset.card_union_of_disjoint hd]
  apply Finset.card_le_card
  intro f hf
  rcases Finset.mem_union.mp hf with h | h
  · obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp h
    exact (Finset.mem_filter.mp hj).1
  · exact (Finset.mem_filter.mp h).1

/-- **Conditional two-key accounting.** -/
theorem five_of_I12 {m W : ℕ} (cnt : BF m → Fin W → Prop) (S : Finset (BF m)) (top : Fin W)
    (I1 : ∀ j, 4 ≤ (privAt cnt S j).card)
    (I2 : (Finset.univ.filter (fun j => j ≠ top ∧ (privAt cnt S j).card = 4)).card ≤
      (multiCl cnt S).card) :
    5 * W - 1 ≤ N S := by
  have base := priv_multi_le cnt S
  have key : ∀ j ∈ (Finset.univ : Finset (Fin W)),
      (if j = top then 4 else 5) ≤ (privAt cnt S j).card +
        (if j ≠ top ∧ (privAt cnt S j).card = 4 then 1 else 0) := by
    intro j _
    have := I1 j
    by_cases h : j = top
    · subst h; simp; omega
    · by_cases h4 : (privAt cnt S j).card = 4 <;> simp [h, h4] <;> omega
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_add_distrib, ← Finset.card_filter] at hsum
  have hW : ∑ j : Fin W, (if j = top then 4 else 5) + 1 = 5 * W := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ top)]
    have e : ∑ x ∈ Finset.univ.erase top, (if x = top then 4 else 5) =
        ∑ x ∈ Finset.univ.erase top, 5 := by
      apply Finset.sum_congr rfl
      intro x hx
      simp [Finset.ne_of_mem_erase hx]
    rw [e, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, if_pos rfl, smul_eq_mul]
    have : 1 ≤ W := Fin.pos top
    omega
  omega

end SortVsCheck
