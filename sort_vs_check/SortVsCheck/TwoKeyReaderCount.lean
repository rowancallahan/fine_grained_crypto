module

public import SortVsCheck.TwoKeyPairDegenerate

/-!
# The reader count for a pair tie (derivation level)

Three gate-local moves make a gate degenerate under the tie `a_j = b_j = 0` (`embAt w j`):
* it reads `a_j` or `b_j` (possibly negated) directly (`degen_of_lit_input`);
* it reads a gate whose restriction is constant (`degen_of_const_parent`);
* its two inputs restrict to the same class up to complement (`degen_of_merged_inputs`).

`TwoKeyPairTieCount` (OPEN): some pair position has six gates of these three kinds (on the family,
or on the dual family). It implies `TwoKeyPairTieSixDegenerate`, hence three-key separation.
On the 1915 optimal `SORT(2,3)` circuits the middle pair has exactly 7 gates of the first two kinds.
-/

@[expose] public section
namespace SortVsCheck
open scoped Classical
open Theta

theorem unary_triv_or {n : ℕ} (F u : BF n) (φ : Bool → Bool) (h : ∀ y, F y = φ (u y)) :
    Triv F ∨ norm F = norm u := by
  rcases h0 : φ false <;> rcases h1 : φ true
  · exact Or.inl (Or.inl ⟨false, by funext y; rw [h]; generalize u y = v; cases v <;> simp [h0, h1]⟩)
  · exact Or.inr (by congr 1; funext y; rw [h]; generalize u y = v; cases v <;> simp [h0, h1])
  · right
    have : F = fun y => !u y := by funext y; rw [h]; generalize u y = v; cases v <;> simp [h0, h1]
    rw [this, norm_not]
  · exact Or.inl (Or.inl ⟨true, by funext y; rw [h]; generalize u y = v; cases v <;> simp [h0, h1]⟩)

/-- Inputs merged after the substitution: the gate is degenerate. -/
theorem degen_of_merged_inputs {n m : ℕ} (e : (Fin n → Bool) → (Fin m → Bool)) (g U V : ℕ → BF m)
    (op : ℕ → Bool → Bool → Bool) (i : ℕ) (hg : g i = fun z => op i (U i z) (V i z))
    (hm : norm (precomp e (U i)) = norm (precomp e (V i))) : Degen e g U V i := by
  set u := precomp e (U i)
  set v := precomp e (V i)
  have hv : v = u ∨ v = fun y => !u y := by
    have e1 : norm v = norm u := hm.symm
    have neg : ∀ {p q : BF n}, (fun y => !p y) = q → p = fun y => !q y := by
      intro p q h; funext y; rw [← h]; simp
    rcases norm_cases v with hv' | hv' <;> rcases norm_cases u with hu | hu
    · exact Or.inl (hv'.symm.trans (e1.trans hu))
    · exact Or.inr (hv'.symm.trans (e1.trans hu))
    · exact Or.inr (neg (hv'.symm.trans (e1.trans hu)))
    · left
      have := neg (hv'.symm.trans (e1.trans hu))
      rw [this]; funext y; simp
  have hF : ∀ y, precomp e (g i) y = op i (u y) (v y) := by
    intro y; simp only [precomp, hg, u, v]
  rcases hv with hv | hv
  · rcases unary_triv_or (precomp e (g i)) u (fun b => op i b b) (fun y => by rw [hF, hv]) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rcases unary_triv_or (precomp e (g i)) u (fun b => op i b (!b)) (fun y => by rw [hF, hv]) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-- A gate reading `a_j` or `b_j`, possibly negated, is degenerate under the tie at `j`. -/
theorem degen_of_lit_input {w : ℕ} (j : Fin (w + 2)) (g U V : ℕ → BF (2 * (w + 2)))
    (op : ℕ → Bool → Bool → Bool) (i : ℕ) (hg : g i = fun z => op i (U i z) (V i z)) (r : Fin 2)
    (b : Bool) (hU : U i = fun z => xor b (z (pos r j))) : Degen (embAt w j) g U V i :=
  degen_of_const_input _ g U V op i hg ⟨xor b false, by rw [hU]; funext y; simp [precomp, embAt]⟩


/-- One gate of the derivation is of one of the three local kinds under the tie at `j`. -/
def LocalDegen {w : ℕ} (j : Fin (w + 2)) (g U V : ℕ → BF (2 * (w + 2))) (i : ℕ) : Prop :=
  (∃ (r : Fin 2) (b : Bool), U i = (fun z => xor b (z (pos r j))) ∨ V i = (fun z => xor b (z (pos r j)))) ∨
  (∃ l < i, (U i = g l ∨ V i = g l) ∧ ∃ c, precomp (embAt w j) (g l) = fun _ => c) ∨
  norm (precomp (embAt w j) (U i)) = norm (precomp (embAt w j) (V i))

theorem degen_of_local {w : ℕ} (j : Fin (w + 2)) (g U V : ℕ → BF (2 * (w + 2)))
    (op : ℕ → Bool → Bool → Bool) (i : ℕ) (hg : g i = fun z => op i (U i z) (V i z))
    (h : LocalDegen j g U V i) : Degen (embAt w j) g U V i := by
  -- the gate with its inputs swapped has the same function
  have hg' : g i = fun z => (fun l a b => op l b a) i (V i z) (U i z) := hg
  have swap : ∀ {X Y : ℕ → BF (2 * (w + 2))}, Degen (embAt w j) g X Y i → Degen (embAt w j) g Y X i :=
    fun h => by rcases h with h | h | h
                · exact Or.inl h
                · exact Or.inr (Or.inr h)
                · exact Or.inr (Or.inl h)
  rcases h with ⟨r, b, hU | hV⟩ | ⟨l, -, hU | hV, hc⟩ | hm
  · exact degen_of_lit_input j g U V op i hg r b hU
  · exact swap (degen_of_lit_input j g V U (fun l a b => op l b a) i hg' r b hV)
  · exact degen_of_const_parent _ g U V op i l hg hU hc
  · exact swap (degen_of_const_parent _ g V U (fun l a b => op l b a) i l hg' hV hc)
  · exact degen_of_merged_inputs _ g U V op i hg hm

/-- **OPEN (reader count); REFUTED at table level: `SortVsCheck.CircTest.astraAllPairs_tables` (AstraAllPairs.lean) is a 74-gate width-3 sorter with local count 5 at every pair and both constants. A formal `¬` needs the gate-list ↔ `Theta.Der` bridge (CircTestBridge.lean, steps (b), (c)); not yet proved.** -/
def TwoKeyPairTieCount : Prop :=
  ∀ w : ℕ, 1 ≤ w → ∀ S : Finset (BF (2 * (w + 2))), SL S →
    (∀ p, IsWire S (fun z => sort2 (w + 2) z p)) →
    ∀ (k : ℕ) (g : ℕ → BF (2 * (w + 2))) (op : ℕ → Bool → Bool → Bool) (U V : ℕ → BF (2 * (w + 2))),
      Der S k g op U V →
    ∀ (k' : ℕ) (g' : ℕ → BF (2 * (w + 2))) (op' : ℕ → Bool → Bool → Bool)
      (U' V' : ℕ → BF (2 * (w + 2))), Der (S.image dual) k' g' op' U' V' →
      ∃ j : Fin (w + 2),
        (∃ I : Finset ℕ, 6 ≤ I.card ∧ ∀ i ∈ I, i < k ∧ LocalDegen j g U V i) ∨
          (∃ I : Finset ℕ, 6 ≤ I.card ∧ ∀ i ∈ I, i < k' ∧ LocalDegen j g' U' V' i)

theorem pairDegenerate_of_count (H : TwoKeyPairTieCount) : TwoKeyPairTieSixDegenerate := by
  intro w hw S hS hW k g op U V D k' g' op' U' V' D'
  obtain ⟨j, h⟩ := H w hw S hS hW k g op U V D k' g' op' U' V' D'
  refine ⟨j, ?_⟩
  rcases h with ⟨I, h6, hI⟩ | ⟨I, h6, hI⟩
  · exact Or.inl ⟨I, h6, fun i hi =>
      ⟨(hI i hi).1, degen_of_local j g U V op i (D.gate i (hI i hi).1) (hI i hi).2⟩⟩
  · exact Or.inr ⟨I, h6, fun i hi =>
      ⟨(hI i hi).1, degen_of_local j g' U' V' op' i (D'.gate i (hI i hi).1) (hI i hi).2⟩⟩

theorem strictSeparation_three_of_pairCount (H : TwoKeyPairTieCount) {W : ℕ} (hW : 1 ≤ W) :
    StrictSeparation 3 W :=
  strictSeparation_three_of_pairDegenerate (pairDegenerate_of_count H) hW

end SortVsCheck

#print axioms SortVsCheck.strictSeparation_three_of_pairCount
