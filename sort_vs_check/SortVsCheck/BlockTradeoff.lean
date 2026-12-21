module

public import SortVsCheck.TopBlock

/-!
# Top block trade-off: missing typed classes paid by frontier gates

**REFUTED:** `not_typedPlusUntyped` (BlockTradeoffRefute.lean), from `not_topBlockSplit`
(TopBlockSplitRefute.lean: the 17-gate width-3 circuit `advC` has typed lost ≤ 8 and frontier ≤ 2
at every tie vector) and the proved `topBlockSplit_of_tradeoff`. Old: frontier ≥ 2 + (10 − typed).
Why it fails: the untyped lost classes are not all frontier gates (dead gates built only from dead
gates, e.g. a0 ⊕ b0 from the two level-0 outputs, and lost non-dead gates without a dead input).
New target: count all lost classes, `DeadFrontierRest` below (BlockTradeoffRefute.lean). Kept for
reference; the path lemma and the both-reader charging below remain valid.

`TypedPlusUntyped` (formerly OPEN): for some tie vector of the top block, in every derivation,
`|frontier| ≥ 2 + (10 − |typed lost|)`: every typed class missing from the ten (by a coincidence:
reader = reader across levels, output = reader, reader = swap) is paid by one extra frontier gate
(a lost, untyped gate with a dead input). It implies `TopBlockSplit` (`topBlockSplit_of_tradeoff`).
It is stronger than `TopBlockSplit` when `|typed lost| ≥ 11` (it still asks for two frontier
gates); data (typed ≤ 10 throughout, untyped ≥ 4 when typed ≤ 9) are consistent with it.

PROVED (charging for the easiest coincidence, a gate reading both literals of one block level):
* `reach_frontier` (path lemma): a dead gate with a feed path to a non-dead gate yields a frontier
  gate (the first non-dead gate on the path).
* `bothReader_dead`: a gate whose two inputs are (±) block literals is dead under the block tie.
* `bothReader_charge`: a both-reader that reaches a non-dead gate yields a frontier gate, which is
  lost and untyped (`blk_frontier_lost_untyped`).
Not proved: that distinct coincidences are charged to *distinct* frontier gates.
-/

@[expose] public section
namespace SortVsCheck
open scoped Classical
open Theta

/-- **REFUTED (TypedPlusUntyped)**, see module doc. -/
def TypedPlusUntyped : Prop :=
  ∀ w : ℕ, ∀ S : Finset (BF (2 * (w + 3))), SL S → (∀ p, IsWire S (fun z => sort2 (w + 3) z p)) →
    ∃ c0 c1 : Bool, ∀ (k : ℕ) (g : ℕ → BF (2 * (w + 3))) (op : ℕ → Bool → Bool → Bool)
      (U V : ℕ → BF (2 * (w + 3))), Der S k g op U V →
      2 + (10 - (typedLost w k c0 c1 g U V).card) ≤ (frontierB w k c0 c1 g U V).card

theorem topBlockSplit_of_tradeoff (H : TypedPlusUntyped) : TopBlockSplit := by
  intro w S hS hW
  obtain ⟨c0, c1, h⟩ := H w S hS hW
  exact ⟨c0, c1, fun k g op U V D => by have := h k g op U V D; omega⟩

theorem topBlock2_of_tradeoff (H : TypedPlusUntyped) : TopBlock2 :=
  topBlock2_of_split (topBlockSplit_of_tradeoff H)

/-- Feed path from gate `l` to gate `i`. -/
inductive Reach {m : ℕ} (g U V : ℕ → BF m) : ℕ → ℕ → Prop
  | refl (l : ℕ) : Reach g U V l l
  | step {l j i : ℕ} : Reach g U V l j → j < i → (U i = g j ∨ V i = g j) → Reach g U V l i

/-- **Path lemma.** -/
theorem reach_frontier {w k : ℕ} (c0 c1 : Bool) {g U V : ℕ → BF (2 * (w + 3))} {l i : ℕ}
    (hr : Reach g U V l i) (hik : i < k) (hl : DeadB w c0 c1 g l) (hi : ¬ DeadB w c0 c1 g i) :
    ∃ x ∈ frontierB w k c0 c1 g U V, True := by
  induction hr with
  | refl => exact absurd hl hi
  | @step j i hlj hji hin ih =>
    by_cases hj : DeadB w c0 c1 g j
    · exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hik, hi, j, hji, hin, hj⟩, trivial⟩
    · exact ih (hji.trans hik) hj

/-- A gate reading two block literals is dead under the block tie. -/
theorem bothReader_dead {w k : ℕ} {T : Finset (BF (2 * (w + 3)))} {g U V : ℕ → BF (2 * (w + 3))}
    {op : ℕ → Bool → Bool → Bool} (D : Der T k g op U V) (c0 c1 : Bool) {i : ℕ} (hi : i < k)
    {r s : Fin 2} {l l' : Fin (w + 3)} (hl : l.val < 2) (hl' : l'.val < 2) {b b' : Bool}
    (hU : U i = fun z => xor b (litBk w r l z)) (hV : V i = fun z => xor b' (litBk w s l' z)) :
    DeadB w c0 c1 g i := by
  obtain ⟨x, hx⟩ := lit_blk_const w c0 c1 r l hl
  obtain ⟨y, hy⟩ := lit_blk_const w c0 c1 s l' hl'
  refine ⟨op i (xor b x) (xor b' y), funext fun z => ?_⟩
  have e1 := congrFun hx z; have e2 := congrFun hy z
  simp only [precomp] at e1 e2 ⊢
  rw [D.gate i hi]; simp only; rw [hU, hV]; simp only; rw [e1, e2]

/-- **Charging for a both-reader.** -/
theorem bothReader_charge {w k : ℕ} {T : Finset (BF (2 * (w + 3)))} {g U V : ℕ → BF (2 * (w + 3))}
    {op : ℕ → Bool → Bool → Bool} (D : Der T k g op U V) (c0 c1 : Bool) {l i : ℕ} (hlk : l < k)
    {r s : Fin 2} {a a' : Fin (w + 3)} (ha : a.val < 2) (ha' : a'.val < 2) {b b' : Bool}
    (hU : U l = fun z => xor b (litBk w r a z)) (hV : V l = fun z => xor b' (litBk w s a' z))
    (hr : Reach g U V l i) (hik : i < k) (hi : ¬ DeadB w c0 c1 g i) :
    ∃ x ∈ frontierB w k c0 c1 g U V, lostGate (blk w c0 c1) g x ∧ ¬ BlkTyped w g U V x := by
  obtain ⟨x, hx, -⟩ := reach_frontier c0 c1 hr hik (bothReader_dead D c0 c1 hlk ha ha' hU hV) hi
  obtain ⟨hxr, hnd, j, hjx, hin, hj⟩ := Finset.mem_filter.mp hx
  exact ⟨x, hx, blk_frontier_lost_untyped D c0 c1 (Finset.mem_range.mp hxr) hnd hjx hin hj⟩

end SortVsCheck

#print axioms SortVsCheck.topBlock2_of_tradeoff
#print axioms SortVsCheck.bothReader_charge
