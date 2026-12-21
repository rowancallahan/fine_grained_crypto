module

public import SortVsCheck.DeepCShape

/-!
# Deep pieces at interior levels, with the third-reader branch

Machine data (widths 4–8): every deep tie with loss 5 is at the bottom level, and at interior deep
levels `2 ≤ j ≤ m − 2` the sixth class is a successor of a constant reader (~95%) or a third reader
(an S4-type gate). So the pieces are restricted to interior deep levels, and the "sixth" may be any
loss `≥ 6` (covering the third-reader case) or a non-S4 lost gate.

* `IDeepA` (OPEN): `DeepA` at interior deep levels.
* `IDeepC` (OPEN): some interior deep level at which every tie losing `≥ 5` loses `≥ 6` or loses a
  non-S4-type gate.
* `deepSix_of_IA_IC` (PROVED): `IDeepA → IDeepC → DeepSix`.
* `ConstReaderExistsAt j` (OPEN): at level `j`, in every derivation of the tied family, some reader
  restricts to a constant (true on all data at interior deep levels).
* `iDeepC_of_const` (PROVED): `ConstReaderExists` + `CConstSucc` at a common interior deep level
  give `IDeepC`.

**Wording against the coordinator's message (old / new / why).**
1. "interior deep levels 2 ≤ j ≤ m−2": `2 ≤ j.val ∧ j.val ≤ w` for width `w + 2`. Exists iff `w ≥ 2`.
2. "2 outputs + swap + ≥ 3 distinct lost readers ⇒ loss ≥ 6": stated directly as the branch
   "loss ≥ 6". Why: a lower bound by named gates needs those gates to be distinct lost indices
   (outputs may themselves be readers), and the assembly only needs the count; the named version is
   a sufficient condition for this branch, not a separate piece.
3. `ConstReaderExists` replaces `CMasked`: the data say the masked case never occurs at deep levels.
Which pieces are provable from the sorter's function alone: none of the three open ones here.
Proved generally: readers and successors of constant readers are lost (`reader_lost`,
`lost_of_const_input`). A reader restricting to a constant is forced at value `c` only if some
reader is AND-type with controlling value `c` or reads both bits; an all-XOR-masked reader set is
semantically possible (masking, STATUS_atom.md), so `ConstReaderExists` needs circuit-level
reasons that are not yet available.
-/

@[expose] public section
namespace SortVsCheck
open scoped Classical
open Theta

/-- Interior deep level of width `w + 2`. -/
def IDeep {w : ℕ} (j : Fin (w + 2)) : Prop := 2 ≤ j.val ∧ j.val ≤ w

/-- **OPEN (IDeepA).** -/
def IDeepA : Prop :=
  ∀ w : ℕ, 2 ≤ w → ∀ S : Finset (BF (2 * (w + 2))), SortFam w S → ∀ j : Fin (w + 2), IDeep j →
    (N (S.image (precomp (embAt w j))) + 5 ≤ N S ∨
      N ((S.image dual).image (precomp (embAt w j))) + 5 ≤ N S) ∧
    ∀ T : Finset (BF (2 * (w + 2))), (T = S ∨ T = S.image dual) →
    ∀ (k : ℕ) (g : ℕ → BF (2 * (w + 2))) (op : ℕ → Bool → Bool → Bool) (U V : ℕ → BF (2 * (w + 2))),
      Der T k g op U V → N (T.image (precomp (embAt w j))) + 5 = N T →
      ∀ i < k, lostGate (embAt w j) g i → S4Type j g U V i

/-- **OPEN (IDeepC).** -/
def IDeepC : Prop :=
  ∀ w : ℕ, 2 ≤ w → ∀ S : Finset (BF (2 * (w + 2))), SortFam w S →
    ∃ j : Fin (w + 2), IDeep j ∧
      ∀ T : Finset (BF (2 * (w + 2))), (T = S ∨ T = S.image dual) →
      ∀ (k : ℕ) (g : ℕ → BF (2 * (w + 2))) (op : ℕ → Bool → Bool → Bool)
        (U V : ℕ → BF (2 * (w + 2))), Der T k g op U V →
        N (T.image (precomp (embAt w j))) + 5 ≤ N T →
        N (T.image (precomp (embAt w j))) + 6 ≤ N T ∨
          ∃ i < k, lostGate (embAt w j) g i ∧ ¬ S4Type j g U V i

theorem deepSix_of_IA_IC (hA : IDeepA) (hC : IDeepC) : DeepSix := by
  intro w hw S hS
  obtain ⟨j, hj, hc⟩ := hC w hw S hS
  obtain ⟨hfive, htyped⟩ := hA w hw S hS j hj
  refine ⟨j, hj.1, ?_⟩
  have key : ∀ T : Finset (BF (2 * (w + 2))), (T = S ∨ T = S.image dual) →
      N (T.image (precomp (embAt w j))) + 5 ≤ N T → N (T.image (precomp (embAt w j))) + 6 ≤ N T := by
    intro T hT h5
    have hTf : SL T := by rcases hT with rfl | rfl; exact hS.1; exact sl_dual hS.1
    obtain ⟨k, g, op, U, V, D⟩ := exists_der hTf
    rcases hc T hT k g op U V D h5 with h6 | ⟨i, hi, hl, hn⟩
    · exact h6
    · by_contra h6
      exact hn (htyped T hT k g op U V D (by omega) i hi hl)
  rcases hfive with h | h
  · exact Or.inl (key S (Or.inl rfl) h)
  · have := key (S.image dual) (Or.inr rfl) (by rw [N_dual]; exact h)
    rw [N_dual] at this
    exact Or.inr this

/-- **OPEN (ConstReaderExistsAt).** Some reader restricts to a constant under the tie. -/
def ConstReaderExistsAt {w : ℕ} (j : Fin (w + 2)) (k : ℕ) (g U V : ℕ → BF (2 * (w + 2))) : Prop :=
  ∃ l < k, ReaderJ j U V l ∧ ∃ b, precomp (embAt w j) (g l) = fun _ => b

/-- **OPEN (IConstPieces).** Some interior deep level carries a constant reader and `CConstSucc`,
in every derivation of `S` and of its dual. -/
def IConstPieces : Prop :=
  ∀ w : ℕ, 2 ≤ w → ∀ S : Finset (BF (2 * (w + 2))), SortFam w S →
    ∃ j : Fin (w + 2), IDeep j ∧
      ∀ T : Finset (BF (2 * (w + 2))), (T = S ∨ T = S.image dual) →
      ∀ (k : ℕ) (g : ℕ → BF (2 * (w + 2))) (op : ℕ → Bool → Bool → Bool)
        (U V : ℕ → BF (2 * (w + 2))), Der T k g op U V →
        ConstReaderExistsAt j k g U V ∧ CConstSuccAt j k g U V

theorem iDeepC_of_const (H : IConstPieces) : IDeepC := by
  intro w hw S hS
  obtain ⟨j, hj, hp⟩ := H w hw S hS
  refine ⟨j, hj, fun T hT k g op U V D _ => Or.inr ?_⟩
  obtain ⟨⟨l, hl, hr, hb⟩, hcs⟩ := hp T hT k g op U V D
  obtain ⟨i, hi, hin, hn⟩ := hcs l hl hr hb
  refine ⟨i, hi, lost_of_const_input _ (embAt_atom w j) D hi ?_, hn⟩
  rcases hin with h | h
  · exact Or.inl (by rw [h]; exact hb)
  · exact Or.inr (by rw [h]; exact hb)

theorem deepSix_of_IA_const (hA : IDeepA) (H : IConstPieces) : DeepSix :=
  deepSix_of_IA_IC hA (iDeepC_of_const H)

end SortVsCheck

#print axioms SortVsCheck.deepSix_of_IA_IC
#print axioms SortVsCheck.deepSix_of_IA_const
