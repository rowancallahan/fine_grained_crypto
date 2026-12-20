module

public import SortVsCheck.TwoKeyReaderCount
public import SortVsCheck.TwoKeyFive

/-!
# Three degenerate gates under the top tie, in every derivation (unconditional)

In every normalised derivation of a two-key sorter family of width `w + 2`, the `0`-tie of the top
pair makes three distinct gates degenerate:
* the gate computing `a_top ∧ b_top` (restriction constant),
* the gate computing `a_top ∨ b_top` (restriction constant),
* the first gate that is not symmetric in `(a_top, b_top)`: its inputs are earlier symmetric gates
  or trivial wires, so one input is `± a_top` or `± b_top`, and it is a direct reader.
-/

@[expose] public section
namespace SortVsCheck
open scoped Classical
open Theta

/-- A trivial function that is not symmetric in `(x, y)` is `± x` or `± y`. -/
theorem triv_notSym {m : ℕ} {x y : Fin m} {u : BF m} (hT : Triv u) (hS : ¬Sym2 x y u) :
    ∃ b, u = (fun z => xor b (z x)) ∨ u = (fun z => xor b (z y)) := by
  rcases hT with ⟨b, rfl⟩ | ⟨i, b, rfl⟩
  · exact absurd (fun z => rfl) hS
  · by_cases hx : i = x
    · exact ⟨b, Or.inl (by rw [hx])⟩
    by_cases hy : i = y
    · exact ⟨b, Or.inr (by rw [hy])⟩
    exact absurd (fun z => by simp [Equiv.swap_apply_of_ne_of_ne hx hy]) hS

theorem degen_top_lit {w : ℕ} (g U V : ℕ → BF (2 * (w + 2))) (op : ℕ → Bool → Bool → Bool) (i : ℕ)
    (hg : g i = fun z => op i (U i z) (V i z)) (r : Fin 2) (b : Bool)
    (hU : U i = fun z => xor b (z (pos r 0))) : Degen (emb0 (w + 1)) g U V i :=
  degen_of_const_input _ g U V op i hg ⟨xor b false, by rw [hU]; funext y; simp [precomp]⟩

/-- **Unconditional:** three degenerate gates under the top `0`-tie, in every derivation. -/
theorem top_three_degenerate {w k : ℕ} {S : Finset (BF (2 * (w + 2)))}
    {g U V : ℕ → BF (2 * (w + 2))} {op : ℕ → Bool → Bool → Bool} (D : Der S k g op U V)
    (hW : ∀ p, IsWire S (fun z => sort2 (w + 2) z p)) :
    ∃ I : Finset ℕ, I.card = 3 ∧ ∀ i ∈ I, i < k ∧ Degen (emb0 (w + 1)) g U V i := by
  have hxy : (pos 0 0 : Fin (2 * (w + 2))) ≠ pos 1 0 := by simp [pos_eq_iff]
  obtain ⟨hm, hM, hoS⟩ := top_data hW
  set a : BF (2 * (w + 2)) := fun z => z (pos 0 0) && z (pos 1 0) with ha
  set o : BF (2 * (w + 2)) := fun z => z (pos 0 0) || z (pos 1 0) with ho
  -- the AND and OR gates
  obtain ⟨ia, hia, hga⟩ := D.cover a hm (and_not_triv' hxy)
  obtain ⟨io, hio, hgo⟩ := D.cover o hM (or_not_triv' hxy)
  have na : norm a = a := norm_eq_self (by simp [ha])
  have no : norm o = o := norm_eq_self (by simp [ho])
  rw [na] at hga
  rw [no] at hgo
  have dA : Degen (emb0 (w + 1)) g U V ia :=
    Or.inl (Or.inl ⟨false, by rw [← hga]; funext y; simp [precomp, ha]⟩)
  have dO : Degen (emb0 (w + 1)) g U V io :=
    Or.inl (Or.inl ⟨false, by rw [← hgo]; funext y; simp [precomp, ho]⟩)
  have sa : Sym2 (pos 0 0) (pos 1 0) a := fun z => by simp [ha, Bool.and_comm]
  have so : Sym2 (pos 0 0) (pos 1 0) o := fun z => by simp [ho, Bool.or_comm]
  -- the first non-symmetric gate
  have hex : ∃ i, i < k ∧ ¬Sym2 (pos 0 0) (pos 1 0) (g i) := by
    obtain ⟨i, hi, e⟩ := D.cover (lowOut w) hoS (lowOut_notTriv w)
    refine ⟨i, hi, fun hs => lowOut_notSym w ?_⟩
    have e' : norm (g i) = norm (lowOut w) := by rw [norm_eq_self (D.z0 i hi), e]
    exact closed_norm (fun op u v => sym2_op op u v) e' hs
  let i0 := Nat.find hex
  obtain ⟨hi0, hns⟩ := Nat.find_spec hex
  have hmin : ∀ j < i0, j < k → Sym2 (pos 0 0) (pos 1 0) (g j) := fun j hj hjk => by
    by_contra h; exact Nat.find_min hex hj ⟨hjk, h⟩
  have symWire : ∀ X : BF (2 * (w + 2)), (Triv X ∨ ∃ j < i0, X = g j) →
      ¬Sym2 (pos 0 0) (pos 1 0) X → ∃ (r : Fin 2) (b : Bool), X = fun z => xor b (z (pos r 0)) := by
    intro X hX hnX
    rcases hX with hT | ⟨j, hj, rfl⟩
    · obtain ⟨b, h | h⟩ := triv_notSym hT hnX
      · exact ⟨0, b, h⟩
      · exact ⟨1, b, h⟩
    · exact absurd (hmin j hj (by omega)) hnX
  have d0 : Degen (emb0 (w + 1)) g U V i0 := by
    have hg := D.gate i0 hi0
    by_cases hU : Sym2 (pos 0 0) (pos 1 0) (U i0)
    · by_cases hV : Sym2 (pos 0 0) (pos 1 0) (V i0)
      · exact absurd (hg ▸ sym2_op (op i0) _ _ hU hV) hns
      · obtain ⟨r, b, hb⟩ := symWire _ (D.wV i0 hi0) hV
        have hg' : g i0 = fun z => (fun l a b => op l b a) i0 (V i0 z) (U i0 z) := hg
        rcases degen_top_lit g V U (fun l a b => op l b a) i0 hg' r b hb with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)
    · obtain ⟨r, b, hb⟩ := symWire _ (D.wU i0 hi0) hU
      exact degen_top_lit g U V op i0 hg r b hb
  -- distinctness
  have hao : ia ≠ io := fun h => and_or_norm_ne hxy (by rw [na, no, hga, hgo, h])
  have ha0 : ia ≠ i0 := fun h => hns (by
    have e : g (Nat.find hex) = g ia := congrArg g h.symm
    rw [e, ← hga]; exact sa)
  have ho0 : io ≠ i0 := fun h => hns (by
    have e : g (Nat.find hex) = g io := congrArg g h.symm
    rw [e, ← hgo]; exact so)
  refine ⟨{ia, io, i0}, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem (by simp [hao, ha0]), Finset.card_pair ho0]
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact ⟨hia, dA⟩
    · exact ⟨hio, dO⟩
    · exact ⟨hi0, d0⟩

/-- Consequence via `degenerate_drop` (the family-level `step4` gives four; this is the
derivation-level count). -/
theorem top_three_drop {w : ℕ} {S : Finset (BF (2 * (w + 2)))} (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => sort2 (w + 2) z p)) :
    N (S.image (precomp (emb0 (w + 1)))) + 3 ≤ N S := by
  obtain ⟨k, g, op, U, V, D⟩ := exists_der hS
  obtain ⟨I, hI, hdeg⟩ := top_three_degenerate D hW
  have := degenerate_drop (emb0 (w + 1)) (emb0_atom (w + 1)) D I hdeg
  omega

end SortVsCheck

#print axioms SortVsCheck.top_three_degenerate
