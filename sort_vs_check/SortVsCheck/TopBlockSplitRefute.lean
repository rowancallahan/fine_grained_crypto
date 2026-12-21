module

public import SortVsCheck.TopBlock
public import SortVsCheck.CircTestLoss
public import SortVsCheck.Adversary

/-!
# `TopBlockSplit` (hence `TypedTenTwoFrontier`) is false

`advC` is a 17-gate width-3 two-key sorter (pool `w3_17.json`, circuit 73). Its top-block loss is 13 at
every tie vector, but in its own derivation (`der_of_red`) only 8 gates are block-typed
(`0, 1, 2, 6, 7, 12, 14, 15`) and only 2 are frontier gates (`5, 10`); gates `4, 8, 9` are dead,
lost, and neither typed nor frontier (they are computed from dead gates only).

PROVED (finite facts by `decide +kernel`, no `native_decide`):
* `adv_counts`: at every `(c0, c1)`, `typedLost.card ≤ 8` and `frontierB.card ≤ 2`;
* `not_topBlockSplit : ¬ TopBlockSplit`, `not_typedTenTwoFrontier : ¬ TypedTenTwoFrontier`.
`TopBlock2` is NOT refuted: the loss here is 13 ≥ 12.

Kernel-checked values of the computable counts `Adv.stats` (`adv_cnts_*`, list per tie vector of
`[loss, typed, frontier, typedMin, frontierMin, sumMin]`); these are table computations, linked to
`typedLost` / `frontierB` only for `advC` (by `adv_counts`).
-/

@[expose] public section
namespace SortVsCheck
open CircTest

/-- `data/core/twokey6/circuits/w3_17.json` circuit 73 (17 gates, width 3). -/
def advC : List (Nat × Nat × Nat) :=
  [(0, 1, 14), (2, 5, 6), (2, 3, 6), (4, 5, 6), (7, 8, 2), (5, 10, 6), (0, 1, 8), (1, 11, 6), (6, 12, 6), (13, 14, 8), (11, 15, 6), (9, 16, 4), (8, 16, 8), (5, 17, 6), (2, 18, 6), (3, 18, 6), (9, 19, 6)]

/-- `data/core/twokey6/circuits/repo2/newupper_4.json` circuit 0 (24 gates, width 4). -/
def advNewUpper4 : List (Nat × Nat × Nat) :=
  [(0, 1, 6), (2, 3, 6), (4, 5, 6), (6, 7, 6), (10, 7, 13), (5, 10, 8), (13, 12, 6), (2, 14, 9), (15, 9, 2), (16, 14, 6), (0, 17, 9), (18, 8, 2), (19, 17, 6), (20, 9, 8), (20, 10, 8), (20, 11, 8), (0, 8, 4), (2, 21, 6), (4, 22, 6), (6, 23, 6), (8, 1, 14), (3, 21, 6), (5, 22, 6), (7, 23, 6)]

/-- `data/core/twokey6/circuits/s23plus1_k4.json` circuit 166 (18 gates, width 3): one frontier gate. -/
def advFront1 : List (Nat × Nat × Nat) :=
  [(0, 1, 6), (2, 5, 6), (3, 5, 6), (7, 8, 14), (4, 5, 6), (2, 3, 6), (2, 9, 6), (0, 6, 4), (0, 1, 14), (1, 12, 6), (6, 15, 8), (12, 16, 6), (10, 17, 8), (5, 18, 6), (11, 17, 8), (3, 20, 6), (4, 18, 6), (11, 21, 6)]

/-- Share-split/re-derivation walk from `advFront1` (22 gates, width 3): no frontier gate. -/
def advFront0 : List (Nat × Nat × Nat) :=
  [(0, 1, 6), (0, 6, 6), (2, 5, 6), (3, 5, 6), (8, 9, 14), (4, 5, 6), (2, 3, 6), (2, 10, 6), (6, 7, 2), (6, 7, 2), (0, 7, 14), (1, 13, 6), (13, 0, 6), (17, 18, 14), (0, 19, 6), (11, 20, 8), (5, 21, 6), (12, 20, 8), (3, 23, 6), (5, 21, 6), (4, 21, 6), (12, 24, 6)]

/-- Walk from `data/astra/four_mask.json` (30 gates, width 4): 8 typed. -/
def advTyped8w4 : List (Nat × Nat × Nat) :=
  [(0, 1, 8), (0, 1, 14), (1, 2, 6), (3, 8, 6), (10, 11, 6), (4, 5, 6), (12, 13, 6), (7, 1, 6), (8, 9, 6), (5, 7, 6), (14, 17, 8), (11, 18, 6), (7, 19, 6), (15, 19, 6), (10, 21, 8), (16, 21, 6), (22, 23, 2), (11, 21, 14), (24, 25, 2), (20, 26, 6), (12, 27, 4), (2, 28, 6), (3, 28, 6), (13, 27, 4), (4, 31, 6), (5, 31, 6), (6, 7, 6), (27, 34, 8), (6, 35, 6), (7, 35, 6)]

/-- `[loss, typed, frontier, typedMin, frontierMin, sumMin]` at the four top-block tie vectors. -/
def advCnts (n w : Nat) (gs : List (Nat × Nat × Nat)) : List (List Nat) :=
  (Adv.stats n w gs).map fun s => [s.loss, s.typed, s.front, s.typedMin, s.frontMin, s.sumMin]

set_option maxHeartbeats 40000000 in
theorem adv_cnts_C : isSorter 6 3 advC = true ∧
    advCnts 6 3 advC = List.replicate 4 [13, 8, 2, 8, 2, 10] := by decide +kernel

set_option maxHeartbeats 40000000 in
theorem adv_cnts_newUpper4 : isSorter 8 4 advNewUpper4 = true ∧
    advCnts 8 4 advNewUpper4 = List.replicate 4 [13, 9, 2, 9, 2, 11] := by decide +kernel

set_option maxHeartbeats 40000000 in
theorem adv_cnts_front1 : isSorter 6 3 advFront1 = true ∧
    advCnts 6 3 advFront1 = List.replicate 4 [14, 11, 1, 10, 1, 11] := by decide +kernel

set_option maxHeartbeats 40000000 in
theorem adv_cnts_front0 : isSorter 6 3 advFront0 = true ∧
    advCnts 6 3 advFront0 = List.replicate 4 [15, 13, 0, 11, 0, 12] := by decide +kernel

set_option maxHeartbeats 40000000 in
theorem adv_cnts_typed8w4 : isSorter 8 4 advTyped8w4 = true ∧
    advCnts 8 4 advTyped8w4 =
      [[19, 8, 6, 8, 5, 14], [19, 8, 5, 8, 4, 13], [19, 8, 5, 8, 4, 13], [19, 8, 6, 8, 5, 14]] := by
  decide +kernel

/-! ## Formal refutation on `advC` -/

open scoped Classical

/-- Residual point (width 1) from its two bits. -/
def y2 (p q : Bool) : Fin (2 * (0 + 1)) → Bool := fun k => if k.val = 0 then p else q

/-- Gates of `advC` that are not block-typed. -/
def advNT : List Nat := [3, 4, 5, 8, 9, 10, 11, 13, 16]

set_option maxHeartbeats 4000000 in
theorem t_wires : ∀ k : Fin 2, ∀ l : Fin 3, ∃ i ∈ List.range 17, ∀ ρ ∈ List.range 64,
    nodeF 3 advC (2 * 3 + i) (zOf 3 ρ) = sort2 3 (zOf 3 ρ) (pos k l) := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem t_nd : ∀ c0 c1 : Bool, ∀ i ∈ [3, 5, 10, 11, 13], ∃ p q : Bool,
    gD 3 advC i (blk 0 c0 c1 (y2 p q)) ≠ gD 3 advC i (blk 0 c0 c1 (y2 false false)) := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem t_out : ∀ i ∈ advNT, ∀ r : Fin 2, ∀ l : Fin (0 + 3), l.val < 2 → ∃ ρ ∈ List.range 64,
    norm (gD 3 advC i) (zOf 3 ρ) ≠ norm (outBk 0 r l) (zOf 3 ρ) := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem t_swap : ∀ i ∈ advNT, ∀ r s : Fin 2, ∀ l l' : Fin (0 + 3), l.val < 2 → l'.val < 2 →
    ∃ ρ ∈ List.range 64, norm (gD 3 advC i) (zOf 3 ρ) ≠
      norm (fun z => xor (outBk 0 r l z) (litBk 0 s l' z)) (zOf 3 ρ) := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem t_rd : ∀ i ∈ advNT, ∀ r : Fin 2, ∀ l : Fin (0 + 3), ∀ b : Bool, l.val < 2 →
    (∃ ρ ∈ List.range 64, UD 3 advC i (zOf 3 ρ) ≠ xor b (litBk 0 r l (zOf 3 ρ))) ∧
    (∃ ρ ∈ List.range 64, VD 3 advC i (zOf 3 ρ) ≠ xor b (litBk 0 r l (zOf 3 ρ))) := by decide +kernel

theorem adv_red : redChk (2 * 3) advC = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem t_dead : ∀ c0 c1 p q : Bool, ∀ i ∈ [0, 2, 4, 6, 8, 9, 12, 14, 15],
    gD 3 advC i (blk 0 c0 c1 (y2 p q)) = gD 3 advC i (blk 0 c0 c1 (y2 false false)) := by decide +kernel

/-- Inputs of the non-dead, non-frontier gates: literals or non-dead gates. -/
theorem t_in : ∀ i ∈ [1, 3, 7, 11, 13, 16],
    (advC[i]!.1 < 6 ∨ advC[i]!.1 - 6 ∈ [3, 5, 10, 11, 13]) ∧
    (advC[i]!.2.1 < 6 ∨ advC[i]!.2.1 - 6 ∈ [3, 5, 10, 11, 13]) := by decide +kernel

theorem adv_len : advC.length = 17 := by decide

theorem adv_D : Theta.Der (SD 3 advC) 17 (gD 3 advC) (opD 3 advC) (UD 3 advC) (VD 3 advC) :=
  adv_len ▸ der_of_red adv_red

theorem y2_eq (y : Fin (2 * (0 + 1)) → Bool) : y = y2 (y ⟨0, by norm_num⟩) (y ⟨1, by norm_num⟩) := by
  funext k
  match k with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

theorem not_dead_of_ne {n m : ℕ} (e : (Fin n → Bool) → (Fin m → Bool)) (f : BF m) (y1 y2 : Fin n → Bool)
    (h : f (e y1) ≠ f (e y2)) : ¬ ∃ b, precomp e f = fun _ => b := by
  rintro ⟨b, hb⟩
  exact h ((congrFun hb y1).trans (congrFun hb y2).symm)

theorem dead_of_all {n m : ℕ} (e : (Fin n → Bool) → (Fin m → Bool)) (f : BF m) (v : Bool)
    (h : ∀ y, f (e y) = v) : ∃ b, precomp e f = fun _ => b := ⟨v, funext h⟩

theorem adv_dead (c0 c1 : Bool) {i : Nat} (hi : i ∈ [0, 2, 4, 6, 8, 9, 12, 14, 15]) :
    DeadB 0 c0 c1 (gD 3 advC) i := by
  unfold DeadB
  refine dead_of_all (blk 0 c0 c1) (gD 3 advC i) (gD 3 advC i (blk 0 c0 c1 (y2 false false))) fun y => ?_
  have h := t_dead c0 c1 (y ⟨0, by norm_num⟩) (y ⟨1, by norm_num⟩) i hi
  rw [← y2_eq y] at h
  exact h

theorem adv_nd (c0 c1 : Bool) {i : Nat} (hi : i ∈ [3, 5, 10, 11, 13]) :
    ¬ DeadB 0 c0 c1 (gD 3 advC) i := by
  obtain ⟨p, q, h⟩ := t_nd c0 c1 i hi
  unfold DeadB
  exact not_dead_of_ne (blk 0 c0 c1) (gD 3 advC i) _ _ h

theorem adv_untyped {i : Nat} (hi : i ∈ advNT) :
    ¬ BlkTyped 0 (gD 3 advC) (UD 3 advC) (VD 3 advC) i := by
  rintro (⟨r, l, hl, e⟩ | ⟨r, l, b, hl, e⟩ | ⟨r, s, l, l', hl, hl', e⟩)
  · obtain ⟨ρ, -, h⟩ := t_out i hi r l hl
    exact h (congrFun e _)
  · obtain ⟨⟨ρ, -, h⟩, ⟨ρ', -, h'⟩⟩ := t_rd i hi r l b hl
    rcases e with e | e
    · exact h (congrFun e _)
    · exact h' (congrFun e _)
  · obtain ⟨ρ, -, h⟩ := t_swap i hi r s l l' hl hl'
    exact h (congrFun e _)

/-- A gate input that is a gate class is the listed input node. -/
theorem adv_input {i l : Nat} (hi : i < 17) (hl : l < i)
    (h : UD 3 advC i = gD 3 advC l ∨ VD 3 advC i = gD 3 advC l) :
    (6 ≤ advC[i]!.1 ∧ l = advC[i]!.1 - 6) ∨ (6 ≤ advC[i]!.2.1 ∧ l = advC[i]!.2.1 - 6) := by
  have hwf := (red_facts adv_red).1
  have key : ∀ a, a < 6 + i → wireD 3 advC a = gD 3 advC l → 6 ≤ a ∧ l = a - 6 := by
    intro a ha e
    by_cases h6 : a < 2 * 3
    · exact absurd (e ▸ (by simp only [wireD, h6, ↓reduceIte]; exact triv_input hwf h6)) (adv_D.nt l (by omega))
    · simp only [wireD, h6, ↓reduceIte] at e
      exact ⟨by omega, (adv_D.inj _ (by omega) _ (by omega) e).symm⟩
  have hw := hwf i (by rw [adv_len]; exact hi)
  have hg : advC[i]! = advC[i]'(by rw [adv_len]; exact hi) := by simp [adv_len, hi]
  rcases h with h | h
  · exact Or.inl (key _ (by rw [hg]; exact hw.1) h)
  · exact Or.inr (key _ (by rw [hg]; exact hw.2) h)

theorem adv_counts (c0 c1 : Bool) :
    (typedLost 0 17 c0 c1 (gD 3 advC) (UD 3 advC) (VD 3 advC)).card ≤ 8 ∧
    (frontierB 0 17 c0 c1 (gD 3 advC) (UD 3 advC) (VD 3 advC)).card ≤ 2 := by
  constructor
  · refine (Finset.card_le_card (t := ([0, 1, 2, 6, 7, 12, 14, 15] : List Nat).toFinset) ?_).trans (by decide)
    intro i hi
    obtain ⟨hr, -, ht⟩ := Finset.mem_filter.mp hi
    have hr := Finset.mem_range.mp hr
    by_contra hn
    exact adv_untyped (i := i) (by simp at hn; simp [advNT]; omega) ht
  · refine (Finset.card_le_card (t := ([5, 10] : List Nat).toFinset) ?_).trans (by decide)
    intro i hi
    obtain ⟨hr, hnd, l, hli, hin, hl⟩ := Finset.mem_filter.mp hi
    have hr := Finset.mem_range.mp hr
    by_contra hn
    have hcase : i ∈ [0, 2, 4, 6, 8, 9, 12, 14, 15] ∨ i ∈ [1, 3, 7, 11, 13, 16] := by
      simp at hn ⊢; omega
    rcases hcase with hd | hs
    · exact hnd (adv_dead c0 c1 hd)
    · obtain ⟨h1, h2⟩ := t_in i hs
      rcases adv_input hr hli hin with ⟨h6, rfl⟩ | ⟨h6, rfl⟩
      · exact adv_nd c0 c1 (h1.resolve_left (by omega)) hl
      · exact adv_nd c0 c1 (h2.resolve_left (by omega)) hl

theorem adv_wires : ∀ p, IsWire (SD 3 advC) (fun z => sort2 3 z p) := by
  intro p
  obtain ⟨k, l, rfl⟩ := pos_surjective p
  obtain ⟨i, hi, h⟩ := t_wires k l
  refine Or.inr ?_
  have e : (fun z => sort2 3 z (pos k l)) = nodeF 3 advC (2 * 3 + i) := by
    funext z
    have := h (rowOf 3 z) (List.mem_range.mpr (rowOf_lt 3 z))
    rw [zOf_rowOf] at this
    exact this.symm
  rw [e]
  simp only [SD, List.mem_toFinset, List.mem_map, List.mem_range]
  exact ⟨i, by rw [adv_len]; exact List.mem_range.mp hi, rfl⟩

/-- **`TopBlockSplit` is false** (hence so is `TypedTenTwoFrontier`): on `advC`, at every tie vector,
the natural derivation has at most 8 typed lost gates and at most 2 frontier gates. -/
theorem not_topBlockSplit : ¬ TopBlockSplit := by
  intro H
  obtain ⟨c0, c1, h⟩ := H 0 (SD 3 advC) (sl_SD (red_facts adv_red).1) adv_wires
  have h1 := h 17 (gD 3 advC) (opD 3 advC) (UD 3 advC) (VD 3 advC) adv_D
  have h2 := adv_counts c0 c1
  omega

theorem not_typedTenTwoFrontier : ¬ TypedTenTwoFrontier :=
  fun H => not_topBlockSplit (topBlockSplit_of_ten_two H)

end SortVsCheck

#print axioms SortVsCheck.not_topBlockSplit
#print axioms SortVsCheck.adv_cnts_front0
