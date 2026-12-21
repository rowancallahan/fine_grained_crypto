module

public import SortVsCheck.Tiny.Sort22dSplit

/-!
# Kernel-friendly variant `gmM` of `gm` (bit-set membership tests, duplicate removal by bit-set)

`gmM_eq : gmM .. = gm ..`; the generated files `Chunk/MainM*.lean` prove `gmM` statements.
-/

@[expose] public section

namespace SortVsCheck

open Cslib.Circuits
open scoped Classical

namespace Sort22d

open Sort22b Sort22c

theorem forall_split {ks big sm : List ℕ} {P : ℕ → Bool}
    (hsub : ∀ x ∈ ks, x ∈ big ∨ x ∈ sm) (hb : ∀ x ∈ big, P x = true) (hs : sm.all P = true) :
    ∀ x ∈ ks, P x = true := by
  intro x hx
  rcases hsub x hx with h | h
  · exact hb x h
  · exact List.all_eq_true.1 hs x h

/-! ### Kernel-friendly variant of `gm`: bit-set membership instead of list scans -/

/-- Bit-set of a list of naturals. -/
def mset : List ℕ → ℕ
  | [] => 0
  | x :: l => (1 <<< x) ||| mset l

theorem testBit_one' (k : ℕ) : (1 : ℕ).testBit k = decide (k = 0) := by
  cases k with
  | zero => decide
  | succ k => simp [Nat.testBit_succ]

theorem testBit_mset (x : ℕ) : ∀ l : List ℕ, (mset l).testBit x = l.contains x
  | [] => by simp [mset]
  | y :: l => by
    simp only [mset, Nat.testBit_or, testBit_mset x l, Nat.testBit_shiftLeft, List.contains_cons,
      testBit_one']
    have : (decide (x ≥ y) && decide (x - y = 0)) = (x == y) := by
      by_cases h : y = x
      · subst h; simp
      · have h1 : ¬ (x - y = 0 ∧ x ≥ y) := by omega
        have h2 : (x == y) = false := by simpa using Ne.symm h
        simp only [h2]
        by_cases h3 : x ≥ y <;> by_cases h4 : x - y = 0 <;> simp_all
    rw [this]

def canonB (n0 : ℕ) (L : List ℕ) (PM : ℕ) (x : ℕ) : Bool :=
  match L with
  | [] => true
  | y :: _ => decide (L.length ≤ n0) || decide (y < x) || !(PM.testBit x)

theorem canonB_eq (n0 : ℕ) (L : List ℕ) (pR : List ℕ) (x : ℕ) :
    canonB n0 L (mset pR) x = canonP n0 L pR x := by
  cases L <;> simp [canonB, canonP, testBit_mset]

/-- Duplicate removal with a bit-set of seen elements (keeps first occurrences). -/
def ddM : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: l, m => if m.testBit x then ddM l m else x :: ddM l (m ||| (1 <<< x))

theorem testBit_pow_self (x y : ℕ) : (1 <<< y).testBit x = (x == y) := by
  simp only [Nat.testBit_shiftLeft, testBit_one']
  by_cases h : y = x
  · subst h; simp
  · have h2 : (x == y) = false := by simpa using Ne.symm h
    simp only [h2]
    by_cases h3 : x ≥ y <;> by_cases h4 : x - y = 0 <;> simp_all <;> omega

theorem mem_ddM {x : ℕ} : ∀ (l : List ℕ) (m : ℕ), x ∈ ddM l m ↔ x ∈ l ∧ m.testBit x = false
  | [], m => by simp [ddM]
  | y :: l, m => by
    unfold ddM
    by_cases h : m.testBit y = true
    · rw [if_pos h, mem_ddM l m]
      simp only [List.mem_cons]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
      · rintro ⟨h1 | h1, h2⟩
        · subst h1; rw [h] at h2; exact absurd h2 (by simp)
        · exact ⟨h1, h2⟩
    · rw [if_neg h]
      have h' : m.testBit y = false := by simpa using h
      simp only [List.mem_cons, mem_ddM l, Nat.testBit_or, testBit_pow_self,
        Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
      constructor
      · rintro (rfl | ⟨h1, h2, h3⟩)
        · exact ⟨Or.inl rfl, h'⟩
        · exact ⟨Or.inr h1, h2⟩
      · rintro ⟨h1 | h1, h2⟩
        · exact Or.inl h1
        · by_cases hxy : x = y
          · exact Or.inl hxy
          · exact Or.inr ⟨h1, h2, hxy⟩

theorem ddM_all (l : List ℕ) (f : ℕ → Bool) : (ddM l 0).all f = (dedupN l).all f := by
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, mem_ddM, mem_dedupN]
  simp

/-- `gm` with membership tests by bit-sets. -/
def gmM (p : ℕ) (U0 U1 : List ℕ) (tg : List ℕ) (K : ℕ) :
    ℕ → List ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | 0, L, S0, S1 => !(okS p K L S0 S1) || (uncT tg L).length != 0
  | k + 1, L, S0, S1 =>
    !(okS p K L S0 S1) ||
    ((uncT tg L).length != 0 &&
      (decide (k + 1 < (uncT tg L).length) ||
        (ddM ((pairsFrom (ws L)).filter fun x =>
          !((mset (ws L)).testBit x) && (x != 0) && canonB 2 L (mset (prevCands L)) x &&
            ((uncT tg L).length != k + 1 || (uncT tg L).any (fun t => hit t x))) 0).all fun x =>
          gmM p U0 U1 tg K k (x :: L) (stepF p false U0 x S0) (stepF p true U1 x S1)))

theorem gmM_eq (p : ℕ) (U0 U1 : List ℕ) (tg : List ℕ) (K : ℕ) : ∀ (k : ℕ) (L : List ℕ)
    (S0 S1 : List (ℕ × ℕ)), gmM p U0 U1 tg K k L S0 S1 = gm p U0 U1 tg K k L S0 S1
  | 0, L, S0, S1 => rfl
  | k + 1, L, S0, S1 => by
    have hf : ∀ x : ℕ, (!((mset (ws L)).testBit x) && (x != 0) && canonB 2 L (mset (prevCands L)) x &&
            ((uncT tg L).length != k + 1 || (uncT tg L).any (fun t => hit t x))) =
        (((uncT tg L).length != k + 1 || (uncT tg L).any (fun t => hit t x)) &&
            !((ws L).contains x) && (x != 0) && canonP 2 L (prevCands L) x) := by
      intro x
      rw [testBit_mset, canonB_eq]
      cases (ws L).contains x <;> cases x != 0 <;> cases canonP 2 L (prevCands L) x <;>
        cases ((uncT tg L).length != k + 1 || (uncT tg L).any (fun t => hit t x)) <;> rfl
    simp only [gmM, gm, hf, ddM_all, gmM_eq p U0 U1 tg K k]

/-- Candidates (children) of a node of `gmM`. -/
def kidsMM (tg : List ℕ) (k : ℕ) (L : List ℕ) : List ℕ :=
  ddM ((pairsFrom (ws L)).filter fun x =>
    !((mset (ws L)).testBit x) && (x != 0) && canonB 2 L (mset (prevCands L)) x &&
      ((uncT tg L).length != k + 1 || (uncT tg L).any (fun t => hit t x))) 0

theorem gmM_split {p : ℕ} {U0 U1 : List ℕ} {FM0 FM1 : List (ℕ × ℕ)} {tg : List ℕ} {K k : ℕ}
    {L : List ℕ}
    (hu : ((uncT tg L).length != 0) = true) (ks : List ℕ) (hk : kidsMM tg k L = ks)
    (h1 : ∀ x ∈ ks, gmM p U0 U1 tg K k (x :: L) (stF p false U0 FM0 (x :: L))
      (stF p true U1 FM1 (x :: L)) = true) :
    gmM p U0 U1 tg K (k + 1) L (stF p false U0 FM0 L) (stF p true U1 FM1 L) = true := by
  have e : gmM p U0 U1 tg K (k + 1) L (stF p false U0 FM0 L) (stF p true U1 FM1 L) =
      (!(okS p K L (stF p false U0 FM0 L) (stF p true U1 FM1 L)) ||
        ((uncT tg L).length != 0 &&
          (decide (k + 1 < (uncT tg L).length) ||
            (kidsMM tg k L).all fun x =>
              gmM p U0 U1 tg K k (x :: L) (stF p false U0 FM0 (x :: L))
                (stF p true U1 FM1 (x :: L))))) := rfl
  rw [e, hu, hk, all_of_forall h1, Bool.or_true, Bool.true_and, Bool.or_true]

end Sort22d
end SortVsCheck
