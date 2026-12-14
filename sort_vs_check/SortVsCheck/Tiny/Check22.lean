module

public import SortVsCheck.CheckerExact
public import Mathlib.Tactic.IntervalCases

/-!
# Two 2-bit keys: a `B₂` checker needs 5 gates (WIP)
-/

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits
open scoped Classical

namespace Chk22

/-- Index of a point of `{0,1}^3`. -/
def idx (x : Fin 3 → Bool) : ℕ := (x 0).toNat + 2 * (x 1).toNat + 4 * (x 2).toNat

theorem idx_lt (x : Fin 3 → Bool) : idx x < 8 := by
  unfold idx
  have h0 := Bool.toNat_le (x 0)
  have h1 := Bool.toNat_le (x 1)
  have h2 := Bool.toNat_le (x 2)
  omega

/-- The function with truth table `n`. -/
def tbl (n : ℕ) : BF 3 := fun x => n.testBit (idx x)

def lit (s : Bool) (a : ℕ) : ℕ := if s then 255 ^^^ a else a

theorem tbl_lit (s : Bool) (a : ℕ) : tbl (lit s a) = fun x => xor s (tbl a x) := by
  funext x
  have h := idx_lt x
  cases s
  · simp [lit]
  · simp only [lit, tbl, ite_true, Nat.testBit_xor]
    generalize idx x = i at h
    have : (255 : ℕ).testBit i = true := by interval_cases i <;> decide
    rw [this]

theorem tbl_and (a b : ℕ) : tbl (a &&& b) = fun x => tbl a x && tbl b x := by
  funext x; simp [tbl, Nat.testBit_and]

theorem tbl_xor (a b : ℕ) : tbl (a ^^^ b) = fun x => xor (tbl a x) (tbl b x) := by
  funext x; simp [tbl, Nat.testBit_xor]

theorem tbl_zero : tbl 0 = fun _ => false := by funext x; simp [tbl]

theorem tbl_x0 : tbl 170 = fun x => x 0 := by
  funext x
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> simp [tbl, idx, h0, h1, h2] <;> decide

theorem tbl_x1 : tbl 204 = fun x => x 1 := by
  funext x
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> simp [tbl, idx, h0, h1, h2] <;> decide

theorem tbl_x2 : tbl 240 = fun x => x 2 := by
  funext x
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> simp [tbl, idx, h0, h1, h2] <;> decide


/-! ### Bool-level normal forms of binary operations -/

theorem op_cases (op : Bool → Bool → Bool) : ∃ r : Bool,
    (∃ c, ∀ p q, op p q = c) ∨ (∀ p q, op p q = xor r p) ∨ (∀ p q, op p q = xor r q) ∨
    (∃ s t : Bool, ∀ p q, op p q = xor r (xor s p && xor t q)) ∨
    (∀ p q, op p q = xor r (xor p q)) := by
  have key : ∀ a b c d : Bool, ∃ r : Bool,
      (∃ c', ∀ p q, (fun p q => if p then (if q then d else c) else (if q then b else a)) p q = c') ∨
      (∀ p q, (fun p q => if p then (if q then d else c) else (if q then b else a)) p q = xor r p) ∨
      (∀ p q, (fun p q => if p then (if q then d else c) else (if q then b else a)) p q = xor r q) ∨
      (∃ s t : Bool, ∀ p q, (fun p q => if p then (if q then d else c) else (if q then b else a)) p q
        = xor r (xor s p && xor t q)) ∨
      (∀ p q, (fun p q => if p then (if q then d else c) else (if q then b else a)) p q
        = xor r (xor p q)) := by decide
  have e : op = fun p q => if p then (if q then op true true else op true false)
      else (if q then op false true else op false false) := by
    funext p q; cases p <;> cases q <;> rfl
  have := key (op false false) (op false true) (op true false) (op true true)
  rw [← e] at this
  exact this

theorem unary_cases (φ : Bool → Bool) :
    (∃ c, ∀ q, φ q = c) ∨ ∃ r : Bool, ∀ q, φ q = xor r q := by
  cases h0 : φ false <;> cases h1 : φ true
  · left; exact ⟨false, fun q => by cases q <;> simp [h0, h1]⟩
  · right; exact ⟨false, fun q => by cases q <;> simp [h0, h1]⟩
  · right; exact ⟨true, fun q => by cases q <;> simp [h0, h1]⟩
  · left; exact ⟨true, fun q => by cases q <;> simp [h0, h1]⟩

/-! ### Candidate gates -/

def pairCands (a b : ℕ) : List ℕ :=
  [lit false a &&& lit false b, lit false a &&& lit true b, lit true a &&& lit false b,
    lit true a &&& lit true b, a ^^^ b]

def pairsFrom : List ℕ → List ℕ
  | [] => []
  | a :: rest => (a :: rest).flatMap (pairCands a) ++ pairsFrom rest

def ws (L : List ℕ) : List ℕ := 170 :: 204 :: 240 :: L

def cands (L : List ℕ) : List ℕ := pairsFrom (ws L)

theorem and_mem_pairCands (a b : ℕ) (s t : Bool) : lit s a &&& lit t b ∈ pairCands a b := by
  cases s <;> cases t <;> simp [pairCands]

theorem and_mem_pairsFrom : ∀ (W : List ℕ) (a b : ℕ), a ∈ W → b ∈ W → ∀ s t : Bool,
    lit s a &&& lit t b ∈ pairsFrom W ∧ a ^^^ b ∈ pairsFrom W
  | [], a, b, ha, _ => by simp at ha
  | x :: xs, a, b, ha, hb => by
    intro s t
    simp only [pairsFrom, List.mem_append, List.mem_flatMap]
    by_cases hax : a = x
    · subst hax
      refine ⟨Or.inl ⟨b, hb, and_mem_pairCands _ _ _ _⟩, Or.inl ⟨b, hb, ?_⟩⟩
      simp [pairCands]
    · by_cases hbx : b = x
      · subst hbx
        have ha' : a ∈ b :: xs := ha
        refine ⟨Or.inl ⟨a, ha', ?_⟩, Or.inl ⟨a, ha', ?_⟩⟩
        · rw [Nat.land_comm]; exact and_mem_pairCands _ _ _ _
        · rw [Nat.xor_comm]; simp [pairCands]
      · have ha' : a ∈ xs := by simpa [hax] using ha
        have hb' : b ∈ xs := by simpa [hbx] using hb
        have := and_mem_pairsFrom xs a b ha' hb' s t
        exact ⟨Or.inr this.1, Or.inr this.2⟩

theorem ws_cases {L : List ℕ} {a : ℕ} (h : a ∈ ws L) : a = 170 ∨ a = 204 ∨ a = 240 ∨ a ∈ L := by
  simp only [ws, List.mem_cons] at h
  tauto

end Chk22
end SortVsCheck
