module

public import SortVsCheck.DeepChain

/-!
# Deep C split by reader shape

Tie at level `j` (value `0` on `T`, value `1` as value `0` on the dual family), on the `Der` layer.
A *reader* of level `j` is a gate with an input equal to `±a_j` or `±b_j`.

PROVED:
* `unary_cases` (C-shape core): with one argument fixed, a binary Boolean operation is constant,
  the identity or negation. So under the tie a reader restricts to a constant or to `±` its other
  input (R1/R2 at the constant-giving value, R3 or R2 at the other).
* `lost_of_degen`, `lost_of_const_input` (C-const): a gate whose input restricts to a constant
  is lost (`lostGate`); in particular every reader is lost, and so is every successor of a reader
  that restricts to a constant.
* `deepC_of_pieces`: `CPieces → DeepC`.

OPEN:
* `CConstSuccAt j`: every reader of level `j` that restricts to a constant has a successor that is
  not of S4 type.
* `CMaskedAt j`: if a tie at `j` losing `≥ 5` has *no* reader restricting to a constant, it loses a
  non-S4-type gate.
* `CPieces`: for every width `≥ 4` sorter family some deep level carries both.

**Wording against the channel (old / new / why).**
1. C-shape: old "every reader is R1, R2 or R3". New: the restriction of a reader is a constant or
   `±` its co-input (`unary_cases`). Why: the assembly uses only this dichotomy; the R1/R2/R3 names
   classify *which* tie value gives the constant, which `CConstSuccAt`/`CMaskedAt` already cover
   by splitting on "some reader restricts to a constant".
2. C-const residual: old "a constant reader at a deep level has a non-S4 successor". New
   `CConstSuccAt j` exactly that, plus the requirement that the successor exists. Why: a constant
   reader with no successor gives nothing.
3. C-masked: old "if every reader is XOR-masked, some non-S4 gate is lost". New: "if no reader
   restricts to a constant" (this includes R2 readers at their non-constant value). Why: that is
   the complementary case of the split, so R2 needs no separate reduction.
4. Both pieces must hold at the *same* deep level, chosen per family (`CPieces`).
-/

@[expose] public section
namespace SortVsCheck
open scoped Classical
open Theta

/-- C-shape core. -/
theorem unary_cases (f : Bool → Bool) : (∃ b, f = fun _ => b) ∨ f = id ∨ f = not := by
  cases h0 : f false <;> cases h1 : f true
  · exact Or.inl ⟨false, funext fun x => by cases x <;> simp [h0, h1]⟩
  · exact Or.inr (Or.inl (funext fun x => by cases x <;> simp [h0, h1]))
  · exact Or.inr (Or.inr (funext fun x => by cases x <;> simp [h0, h1]))
  · exact Or.inl ⟨true, funext fun x => by cases x <;> simp [h0, h1]⟩

variable {n m k : ℕ} {S : Finset (BF m)} {g U V : ℕ → BF m} {op : ℕ → Bool → Bool → Bool}

/-- A degenerate gate (in the sense of `Degen`) is lost. -/
theorem lost_of_degen (e : (Fin n → Bool) → (Fin m → Bool)) (he : ∀ p, Atom (fun y => e y p))
    (D : Der S k g op U V) {i : ℕ} (hi : i < k) (hd : Degen e g U V i) : lostGate e g i := by
  have side : ∀ W : ℕ → BF m, (∀ i < k, Triv (W i) ∨ ∃ j < i, W i = g j) →
      norm (precomp e (g i)) = norm (precomp e (W i)) → lostGate e g i := by
    intro W hW heq
    rcases hW i hi with t | ⟨l, hl, hWl⟩
    · exact Or.inl ((triv_congr heq).mpr (triv_cmp e he t))
    · rw [hWl] at heq
      by_cases ht : Triv (precomp e (g l))
      · exact Or.inl ((triv_congr heq).mpr ht)
      · exact Or.inr ⟨l, hl, ht, heq.symm⟩
  rcases hd with t | h | h
  · exact Or.inl t
  · exact side U D.wU h
  · exact side V D.wV h

/-- C-const: a gate with an input restricting to a constant is lost. -/
theorem lost_of_const_input (e : (Fin n → Bool) → (Fin m → Bool)) (he : ∀ p, Atom (fun y => e y p))
    (D : Der S k g op U V) {i : ℕ} (hi : i < k)
    (hc : (∃ b, precomp e (U i) = fun _ => b) ∨ ∃ b, precomp e (V i) = fun _ => b) :
    lostGate e g i := by
  apply lost_of_degen e he D hi
  rcases hc with hU | hV
  · exact degen_of_const_input e g U V op i (D.gate i hi) hU
  · have h := degen_of_const_input e g V U (fun i a b => op i b a) i (D.gate i hi) hV
    rcases h with t | h | h
    · exact Or.inl t
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)

/-- Reader of level `j`. -/
def ReaderJ {w : ℕ} (j : Fin (w + 2)) (U V : ℕ → BF (2 * (w + 2))) (l : ℕ) : Prop :=
  ∃ (r : Fin 2) (b : Bool), U l = (fun z => xor b (litJ w r j z)) ∨ V l = (fun z => xor b (litJ w r j z))

/-- Every reader is lost under the tie at its level. -/
theorem reader_lost {w k : ℕ} {T : Finset (BF (2 * (w + 2)))} {g U V : ℕ → BF (2 * (w + 2))}
    {op : ℕ → Bool → Bool → Bool} (D : Der T k g op U V) (j : Fin (w + 2)) {l : ℕ} (hl : l < k)
    (hr : ReaderJ j U V l) : lostGate (embAt w j) g l := by
  apply lost_of_const_input _ (embAt_atom w j) D hl
  obtain ⟨r, b, h | h⟩ := hr
  · exact Or.inl ⟨xor b false, by rw [h]; funext y; simp [precomp, embAt, litJ]⟩
  · exact Or.inr ⟨xor b false, by rw [h]; funext y; simp [precomp, embAt, litJ]⟩

/-- **OPEN (CConstSuccAt).** Every reader restricting to a constant has a non-S4-type successor. -/
def CConstSuccAt {w : ℕ} (j : Fin (w + 2)) (k : ℕ) (g U V : ℕ → BF (2 * (w + 2))) : Prop :=
  ∀ l < k, ReaderJ j U V l → (∃ b, precomp (embAt w j) (g l) = fun _ => b) →
    ∃ i < k, (U i = g l ∨ V i = g l) ∧ ¬ S4Type j g U V i

/-- **OPEN (CMaskedAt).** With no reader restricting to a constant, a tie losing `≥ 5` loses a
non-S4-type gate. -/
def CMaskedAt {w : ℕ} (j : Fin (w + 2)) (T : Finset (BF (2 * (w + 2)))) (k : ℕ)
    (g U V : ℕ → BF (2 * (w + 2))) : Prop :=
  (∀ l < k, ReaderJ j U V l → ¬ ∃ b, precomp (embAt w j) (g l) = fun _ => b) →
    N (T.image (precomp (embAt w j))) + 5 ≤ N T →
    ∃ i < k, lostGate (embAt w j) g i ∧ ¬ S4Type j g U V i

/-- **OPEN (CPieces).** Some deep level carries both pieces, in every derivation of `S` and of its
dual. -/
def CPieces : Prop :=
  ∀ w : ℕ, 2 ≤ w → ∀ S : Finset (BF (2 * (w + 2))), SortFam w S →
    ∃ j : Fin (w + 2), 2 ≤ j.val ∧
      ∀ T : Finset (BF (2 * (w + 2))), (T = S ∨ T = S.image dual) →
      ∀ (k : ℕ) (g : ℕ → BF (2 * (w + 2))) (op : ℕ → Bool → Bool → Bool)
        (U V : ℕ → BF (2 * (w + 2))), Der T k g op U V →
        CConstSuccAt j k g U V ∧ CMaskedAt j T k g U V

/-- **`CPieces → DeepC`.** -/
theorem deepC_of_pieces (H : CPieces) : DeepC := by
  intro w hw S hS
  obtain ⟨j, hj, hp⟩ := H w hw S hS
  refine ⟨j, hj, fun T hT k g op U V D h5 => ?_⟩
  obtain ⟨hcs, hcm⟩ := hp T hT k g op U V D
  by_cases hconst : ∃ l < k, ReaderJ j U V l ∧ ∃ b, precomp (embAt w j) (g l) = fun _ => b
  · obtain ⟨l, hl, hr, hb⟩ := hconst
    obtain ⟨i, hi, hin, hn⟩ := hcs l hl hr hb
    refine ⟨i, hi, lost_of_const_input _ (embAt_atom w j) D hi ?_, hn⟩
    rcases hin with h | h
    · exact Or.inl (by rw [h]; exact hb)
    · exact Or.inr (by rw [h]; exact hb)
  · push_neg at hconst
    exact hcm (fun l hl hr hb => by obtain ⟨b, hb⟩ := hb; exact hconst l hl hr b hb) h5

/-- `DeepA`, `CPieces` give `DeepSix`. -/
theorem deepSix_of_A_pieces (hA : DeepA) (H : CPieces) : DeepSix :=
  deepSix_of_A_C hA (deepC_of_pieces H)

end SortVsCheck

#print axioms SortVsCheck.lost_of_const_input
#print axioms SortVsCheck.reader_lost
#print axioms SortVsCheck.deepC_of_pieces
