import SortVsCheck
open SortVsCheck SortVsCheck.CircTest Theta
open scoped Classical
namespace Frontier

/-- newupper_3 (17 gates, width 3). Variables: 2l+i = bit l of key i. -/
def nu : List (Nat × Nat × Nat) :=
  [(0,1,6),(2,3,6),(4,5,6),(2,4,6),(9,7,8),(10,4,9),(0,11,9),(12,6,8),(13,11,6),(14,7,2),(14,8,2),
   (0,6,4),(2,15,6),(4,16,6),(1,0,14),(3,15,6),(5,16,6)]

/-- gate index of output `sort2 (pos k l)`. -/
def oi (k l : Nat) : Nat := if k = 0 then 11 + l else 14 + l

abbrev T : Array Nat := evalC 6 nu
/-- row of the block cube point. -/
def rowB (c0 c1 a b : Bool) : Nat :=
  (if c0 then 3 else 0) + (if c1 then 12 else 0) + (if a then 16 else 0) + (if b then 32 else 0)

theorem nu_red : redChk (2 * 3) nu = true := by decide +kernel
theorem nu_len : nu.length = 17 := by decide

set_option maxHeartbeats 4000000 in
theorem nu_sorts : ∀ r, r < 64 → ∀ k : Fin 2, ∀ l : Fin 3,
    sort2 3 (zOf 3 r) (pos k l) = T[6 + oi k l]!.testBit r := by decide +kernel

/-- gates 4, 7 vanish on every block cube. -/
theorem nu_dead : ∀ c0 c1 a b, T[6 + 4]!.testBit (rowB c0 c1 a b) = false ∧
    T[6 + 7]!.testBit (rowB c0 c1 a b) = false := by decide +kernel

/-- gates 4, 7 are not (±) a block output, nor (±) a block output xor a block literal. -/
theorem nu_untyped : ∀ i ∈ [4, 7], ∀ k < 2, ∀ l < 2, ∀ d : Bool,
    (¬ ∀ r, r < 64 → T[6 + i]!.testBit r = xor d (T[6 + oi k l]!.testBit r)) ∧
    ∀ v < 4, ¬ ∀ r, r < 64 → T[6 + i]!.testBit r = xor d (xor (T[6 + oi k l]!.testBit r) (r.testBit v)) := by
  decide +kernel

/-- gates 2, 10, 13, 16 stay non-trivial and pairwise distinct on every block cube. -/
theorem nu_live : ∀ c0 c1 : Bool, ∀ i ∈ [2, 10, 13, 16], ∀ d : Bool,
    (¬ ∀ a b, T[6 + i]!.testBit (rowB c0 c1 a b) = d) ∧
    (¬ ∀ a b, T[6 + i]!.testBit (rowB c0 c1 a b) = xor d a) ∧
    (¬ ∀ a b, T[6 + i]!.testBit (rowB c0 c1 a b) = xor d b) ∧
    ∀ i' ∈ [2, 10, 13, 16], i ≠ i' →
      ¬ ∀ a b, T[6 + i]!.testBit (rowB c0 c1 a b) = xor d (T[6 + i']!.testBit (rowB c0 c1 a b)) := by
  decide +kernel

theorem rowB_lt (c0 c1 a b : Bool) : rowB c0 c1 a b < 2 ^ (2 * 3) := by
  cases c0 <;> cases c1 <;> cases a <;> cases b <;> decide

theorem blk_val2 (c0 c1 : Bool) (i : Fin 2) (y : Fin (2 * (0 + 1)) → Bool) :
    blk 0 c0 c1 y (pos i (2 : Fin 3)) = y (pos i 0) := by
  have h : (2 : Fin (0 + 3)) = (0 : Fin (0 + 3)).succAbove ((0 : Fin (0 + 2)).succAbove 0) := by decide
  simp only [blk]
  rw [show (2 : Fin 3) = (2 : Fin (0 + 3)) from rfl, h, embIns_succAbove, embIns_succAbove]

theorem blk_row (c0 c1 : Bool) (y : Fin (2 * (0 + 1)) → Bool) :
    blk 0 c0 c1 y = zOf 3 (rowB c0 c1 (y (pos 0 0)) (y (pos 1 0))) := by
  funext p
  obtain ⟨i, l, rfl⟩ := pos_surjective (n := 2) (w := 3) p
  rw [zOf, ofKeys_pos]
  have hl : l = 0 ∨ l = 1 ∨ l = 2 := by revert l; decide
  have hi : i = 0 ∨ i = 1 := by revert i; decide
  rcases hl with rfl | rfl | rfl
  · rw [blk_val0]; rcases hi with rfl | rfl <;> cases c0 <;> cases c1 <;>
      cases y (pos 0 0) <;> cases y (pos 1 0) <;> decide
  · rw [blk_val1]; rcases hi with rfl | rfl <;> cases c0 <;> cases c1 <;>
      cases y (pos 0 0) <;> cases y (pos 1 0) <;> decide
  · rw [blk_val2]; rcases hi with rfl | rfl <;> cases c0 <;> cases c1 <;>
      cases y (pos 0 0) <;> cases y (pos 1 0) <;> decide

theorem nodeB (c0 c1 : Bool) (v : Nat) (y : Fin (2 * (0 + 1)) → Bool) :
    nodeF 3 nu v (blk 0 c0 c1 y) = T[v]!.testBit (rowB c0 c1 (y (pos 0 0)) (y (pos 1 0))) := by
  rw [blk_row, nodeF_table, rowOf_zOf (rowB_lt _ _ _ _)]

def yOf (a b : Bool) : Fin (2 * (0 + 1)) → Bool :=
  ofKeys (n := 2) (w := 1) fun i _ => if i = 0 then a else b

theorem yOf0 (a b : Bool) : yOf a b (pos 0 0) = a := by simp [yOf]
theorem yOf1 (a b : Bool) : yOf a b (pos 1 0) = b := by simp [yOf]

theorem nodeB' (c0 c1 : Bool) (v : Nat) (a b : Bool) :
    nodeF 3 nu v (blk 0 c0 c1 (yOf a b)) = T[v]!.testBit (rowB c0 c1 a b) := by
  rw [nodeB, yOf0, yOf1]

/-- the residual keeps at least 4 classes. -/
theorem four_le_res (c0 c1 : Bool) : 4 ≤ N ((SD 3 nu).image (precomp (blk 0 c0 c1))) := by
  let I : Finset Nat := {2, 10, 13, 16}
  let φ : Nat → BF (2 * (0 + 1)) := fun i => norm (precomp (blk 0 c0 c1) (nodeF 3 nu (2 * 3 + i)))
  have mem : ∀ i ∈ I, i ∈ [2, 10, 13, 16] := fun i hi => by simpa [I] using hi
  have inj : Set.InjOn φ I := by
    intro i hi i' hi' e
    by_contra hne
    obtain ⟨d, hd⟩ : ∃ d, ∀ y, nodeF 3 nu (6 + i) (blk 0 c0 c1 y) = xor d (nodeF 3 nu (6 + i') (blk 0 c0 c1 y)) := by
      rcases norm_eq_cases e with h | h
      · exact ⟨false, fun y => by have := congrFun h y; simp only [precomp] at this; simp [this]⟩
      · exact ⟨true, fun y => by have := congrFun h y; simp only [precomp] at this; simp [this]⟩
    refine (nu_live c0 c1 i (mem i hi) d).2.2.2 i' (mem i' hi') hne fun a b => ?_
    have := hd (yOf a b); rwa [nodeB', nodeB'] at this
  have sub : I.image φ ⊆ (((SD 3 nu).image (precomp (blk 0 c0 c1))).image norm).filter (fun f => ¬Triv f) := by
    intro f hf
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hf
    simp only [Finset.mem_filter, Finset.mem_image]
    refine ⟨⟨_, ⟨nodeF 3 nu (2 * 3 + i), ?_, rfl⟩, rfl⟩, ?_⟩
    · simp only [SD, List.mem_toFinset, List.mem_map, List.mem_range]
      refine ⟨i, ?_, rfl⟩
      have := mem i hi; rw [nu_len]; simp at this; omega
    · intro hT
      rw [triv_norm] at hT
      rcases hT with ⟨b, hb⟩ | ⟨q, b, hq⟩
      · refine (nu_live c0 c1 i (mem i hi) b).1 fun a b' => ?_
        have := congrFun hb (yOf a b'); simp only [precomp] at this; rwa [nodeB'] at this
      · obtain ⟨k, l, rfl⟩ := pos_surjective (n := 2) (w := 1) q
        have hl : l = 0 := Subsingleton.elim _ _
        subst hl
        have hk : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
        rcases hk k with rfl | rfl
        · refine (nu_live c0 c1 i (mem i hi) b).2.1 fun a b' => ?_
          have := congrFun hq (yOf a b'); simp only [precomp] at this; rwa [nodeB', yOf0] at this
        · refine (nu_live c0 c1 i (mem i hi) b).2.2.1 fun a b' => ?_
          have := congrFun hq (yOf a b'); simp only [precomp] at this; rwa [nodeB', yOf1] at this
  calc 4 = I.card := by decide
    _ = (I.image φ).card := (Finset.card_image_of_injOn inj).symm
    _ ≤ _ := Finset.card_le_card sub

theorem out_eq (k : Fin 2) (l : Fin 3) :
    (fun z => sort2 3 z (pos k l)) = nodeF 3 nu (2 * 3 + oi k l) := by
  funext z
  rw [nodeF_table]
  have := nu_sorts (rowOf 3 z) (rowOf_lt 3 z) k l
  rwa [zOf_rowOf] at this

theorem oi_lt (k : Fin 2) (l : Fin 3) : oi k l < 17 := by
  unfold oi; split <;> omega

theorem nu_wires : ∀ p, IsWire (SD 3 nu) (fun z => sort2 3 z p) := by
  intro p
  obtain ⟨k, l, rfl⟩ := pos_surjective (n := 2) (w := 3) p
  refine Or.inr ?_
  rw [out_eq]
  simp only [SD, List.mem_toFinset, List.mem_map, List.mem_range]
  exact ⟨oi k l, by rw [nu_len]; exact oi_lt k l, rfl⟩

abbrev g := gD 3 nu
abbrev U := UD 3 nu
abbrev V := VD 3 nu

theorem nu_der : Der (SD 3 nu) 17 g (opD 3 nu) U V := by
  have := der_of_red nu_red; rwa [nu_len] at this

theorem dead47 (c0 c1 : Bool) {i : Nat} (hi : i = 4 ∨ i = 7) : DeadB 0 c0 c1 g i := by
  refine ⟨cf 3 nu (2 * 3 + i), funext fun y => ?_⟩
  simp only [precomp, g, gD]
  rw [nodeB]
  rcases hi with rfl | rfl
  · rw [(nu_dead c0 c1 _ _).1]; simp
  · rw [(nu_dead c0 c1 _ _).2]; simp

theorem fromNorm {i : Nat} {X : BF (2 * 3)} (h : norm (g i) = norm X) :
    ∃ d, ∀ r, r < 64 → T[6 + i]!.testBit r = xor d (X (zOf 3 r)) := by
  have key : ∃ d, ∀ z, nodeF 3 nu (2 * 3 + i) z = xor d (X z) := by
    rcases norm_eq_cases h with h | h
    · refine ⟨cf 3 nu (2 * 3 + i), fun z => ?_⟩
      have := congrFun h z; simp only [g, gD] at this; rw [← this]; simp
    · refine ⟨!cf 3 nu (2 * 3 + i), fun z => ?_⟩
      have := congrFun h z; simp only [g, gD] at this
      revert this
      cases cf 3 nu (2 * 3 + i) <;> cases nodeF 3 nu (2 * 3 + i) z <;> cases X z <;> simp
  obtain ⟨d, hd⟩ := key
  refine ⟨d, fun r hr => ?_⟩
  have := hd (zOf 3 r)
  rwa [nodeF_table, rowOf_zOf (by simpa using hr)] at this

theorem untyped47 {i : Nat} (hi : i = 4 ∨ i = 7) : ¬ BlkTyped 0 g U V i := by
  have hm : i ∈ [4, 7] := by rcases hi with rfl | rfl <;> simp
  have ho : ∀ (r : Fin 2) (l : Fin 3) (q : Nat), q < 64 →
      outBk 0 r l (zOf 3 q) = T[6 + oi r l]!.testBit q := fun r l q hq => nu_sorts q hq r l
  rintro (⟨r, l, hl, hr⟩ | ⟨r, l, b, hl, hr⟩ | ⟨r, s, l, l', hl, hl', hr⟩)
  · obtain ⟨d, hd⟩ := fromNorm hr
    refine (nu_untyped i hm r r.isLt l hl d).1 fun q hq => ?_
    rw [hd q hq, ho r l q hq]
  · have litT : Triv (fun z : Fin (2 * (0 + 3)) → Bool => xor b (litBk 0 r l z)) :=
      Or.inr ⟨pos r l, b, rfl⟩
    have hUV : ∃ j j', j < 17 ∧ j' < 17 ∧ U i = g j ∧ V i = g j' := by
      rcases hi with rfl | rfl
      · exact ⟨3, 1, by norm_num, by norm_num, rfl, rfl⟩
      · exact ⟨6, 0, by norm_num, by norm_num, rfl, rfl⟩
    obtain ⟨j, j', hj, hj', eU, eV⟩ := hUV
    rcases hr with h | h
    · exact nu_der.nt j hj (by rw [← eU, h]; exact litT)
    · exact nu_der.nt j' hj' (by rw [← eV, h]; exact litT)
  · obtain ⟨d, hd⟩ := fromNorm hr
    have hv : 2 * (l' : Nat) + s < 4 := by omega
    refine (nu_untyped i hm r r.isLt l hl d).2 _ hv fun q hq => ?_
    rw [hd q hq, ho r l q hq]
    simp [litBk, zOf]

/-- For every tie vector, typed lost + frontier ≤ 11 in the circuit's own derivation. -/
theorem nu_bound (c0 c1 : Bool) :
    (typedLost 0 17 c0 c1 g U V).card + (frontierB 0 17 c0 c1 g U V).card ≤ 11 := by
  have D := nu_der
  have hex := der_exact_loss (blk 0 c0 c1) (blk_atom 0 c0 c1) D
  have hN := N_SD_le 3 nu
  rw [nu_len] at hN
  have h4 := four_le_res c0 c1
  set L := (Finset.range 17).filter (lostGate (blk 0 c0 c1) g) with hL
  have hLc : L.card ≤ 13 := by omega
  have lostDead : ∀ i, i = 4 ∨ i = 7 → i ∈ L := by
    intro i hi
    obtain ⟨b, hb⟩ := dead47 c0 c1 hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Or.inl (Or.inl ⟨b, hb⟩)⟩
  have hsub : typedLost 0 17 c0 c1 g U V ∪ frontierB 0 17 c0 c1 g U V ⊆ (L.erase 4).erase 7 := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨hr, hl, ht⟩ := Finset.mem_filter.mp hx
      have h4 : x ≠ 4 := fun e => untyped47 (Or.inl rfl) (e ▸ ht)
      have h7 : x ≠ 7 := fun e => untyped47 (Or.inr rfl) (e ▸ ht)
      exact Finset.mem_erase.mpr ⟨h7, Finset.mem_erase.mpr ⟨h4, Finset.mem_filter.mpr ⟨hr, hl⟩⟩⟩
    · obtain ⟨hr, hnd, l, hli, hin, hl⟩ := Finset.mem_filter.mp hx
      have h4 : x ≠ 4 := fun e => hnd (e ▸ dead47 c0 c1 (Or.inl rfl))
      have h7 : x ≠ 7 := fun e => hnd (e ▸ dead47 c0 c1 (Or.inr rfl))
      exact Finset.mem_erase.mpr ⟨h7, Finset.mem_erase.mpr ⟨h4, Finset.mem_filter.mpr ⟨hr,
        (blk_frontier_lost_untyped D c0 c1 (Finset.mem_range.mp hr) hnd hli hin hl).1⟩⟩⟩
  have hdisj : Disjoint (typedLost 0 17 c0 c1 g U V) (frontierB 0 17 c0 c1 g U V) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨hr, -, ht⟩ := Finset.mem_filter.mp hx
    obtain ⟨-, hnd, l, hli, hin, hl⟩ := Finset.mem_filter.mp hx'
    exact (blk_frontier_lost_untyped D c0 c1 (Finset.mem_range.mp hr) hnd hli hin hl).2 ht
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨by decide, lostDead 7 (Or.inr rfl)⟩),
    Finset.card_erase_of_mem (lostDead 4 (Or.inl rfl))] at hc
  omega

/-- **`TopBlockSplit` is false.** -/
theorem not_topBlockSplit : ¬ TopBlockSplit := by
  intro H
  obtain ⟨c0, c1, h⟩ := H 0 (SD 3 nu) (sl_SD (red_facts nu_red).1) nu_wires
  have := h 17 g (opD 3 nu) U V nu_der
  have := nu_bound c0 c1
  omega

/-- **`TypedTenTwoFrontier` is false.** -/
theorem not_typedTenTwoFrontier : ¬ TypedTenTwoFrontier :=
  fun H => not_topBlockSplit (topBlockSplit_of_ten_two H)

end Frontier

#print axioms Frontier.not_topBlockSplit
#print axioms Frontier.not_typedTenTwoFrontier
