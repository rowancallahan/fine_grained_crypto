module

public import SortVsCheck.CircTestLoss

/-! Class-loss bridge at either tie value `c` (`embIns (w+1) c j`, rows `tieMask … j c`). -/

@[expose] public section
namespace SortVsCheck.CircTest
open SortVsCheck
open scoped Classical

theorem tieMask_testBitC (n j r : Nat) (c : Bool) :
    (tieMask n j c).testBit r =
      decide (r < 2 ^ n ∧ r.testBit (2 * j) = c ∧ r.testBit (2 * j + 1) = c) := by
  unfold tieMask
  rw [testBit_foldl_set (fun r => ((r >>> (2 * j)) % 2 = 1) = (c = true) ∧
    ((r >>> (2 * j + 1)) % 2 = 1) = (c = true))]
  rw [testBit_eq_shift r (2 * j), testBit_eq_shift r (2 * j + 1)]
  simp only [Nat.zero_testBit, Bool.false_or, List.mem_range]
  cases c <;> by_cases h1 : (r >>> (2 * j)) % 2 = 1 <;> by_cases h2 : (r >>> (2 * j + 1)) % 2 = 1 <;> simp [h1, h2]

theorem tie_rowsC {w : Nat} {c : Bool} (j : Fin (w + 2)) {r : Nat} (h0 : r.testBit (2 * j) = c)
    (h1 : r.testBit (2 * j + 1) = c) : ∃ z', embIns (w + 1) c j z' = zOf (w + 2) r := by
  refine ⟨ofKeys fun i k => r.testBit (2 * (j.succAbove k : Nat) + i), ?_⟩
  funext p
  obtain ⟨i, l, rfl⟩ := pos_surjective p
  cases l using Fin.succAboveCases j with
  | x =>
    simp only [embIns_same, zOf, ofKeys_pos]
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with h | h <;> subst h <;> simp_all
  | p k => simp [zOf]

theorem bits_on_tieC {w : Nat} {gs : List (Nat × Nat × Nat)} (c : Bool) (j : Fin (w + 2)) (u v : Nat) (d : Bool)
    (h : ∀ z', nodeF (w + 2) gs u (embIns (w + 1) c j z') = xor d (nodeF (w + 2) gs v (embIns (w + 1) c j z'))) :
    constOn (tieMask (2 * (w + 2)) j c)
      ((evalC (2 * (w + 2)) gs)[u]! ^^^ (evalC (2 * (w + 2)) gs)[v]!) = true := by
  apply constOn_of_bits (d := d)
  intro r hm
  rw [tieMask_testBitC] at hm
  simp only [decide_eq_true_eq] at hm
  obtain ⟨hr, h0, h1⟩ := hm
  obtain ⟨z', hz⟩ := tie_rowsC j h0 h1
  have := h z'
  rw [hz, nodeF_table, nodeF_table, rowOf_zOf hr] at this
  rw [Nat.testBit_xor, this]
  cases d <;> simp

theorem const_on_tieC {w : Nat} {gs : List (Nat × Nat × Nat)} (c : Bool) (j : Fin (w + 2)) (u : Nat) (d : Bool)
    (h : ∀ z', nodeF (w + 2) gs u (embIns (w + 1) c j z') = d) :
    constOn (tieMask (2 * (w + 2)) j c) (evalC (2 * (w + 2)) gs)[u]! = true := by
  apply constOn_of_bits (d := d)
  intro r hm
  rw [tieMask_testBitC] at hm
  simp only [decide_eq_true_eq] at hm
  obtain ⟨hr, h0, h1⟩ := hm
  obtain ⟨z', hz⟩ := tie_rowsC j h0 h1
  have := h z'
  rwa [hz, nodeF_table, rowOf_zOf hr] at this

/-- **Restricted class count from tables.** -/
theorem card_le_N_resC {w : Nat} {gs : List (Nat × Nat × Nat)} (hwf : WF (2 * (w + 2)) gs)
    (c : Bool) (j : Fin (w + 2)) (I : Finset Nat) (hI : ∀ i ∈ I, i < gs.length)
    (hnt : ∀ i ∈ I, resNontriv (2 * (w + 2)) (evalC (2 * (w + 2)) gs) (tieMask (2 * (w + 2)) j c) i = true)
    (hds : ∀ i ∈ I, ∀ i' ∈ I, i ≠ i' →
      resDistinct (2 * (w + 2)) (evalC (2 * (w + 2)) gs) (tieMask (2 * (w + 2)) j c) i i' = true) :
    I.card ≤ N ((SD (w + 2) gs).image (precomp (embIns (w + 1) c j))) := by
  let φ : Nat → BF (2 * (w + 1)) := fun i => norm (precomp (embIns (w + 1) c j) (nodeF (w + 2) gs (2 * (w + 2) + i)))
  have inj : Set.InjOn φ I := by
    intro i hi i' hi' e
    by_contra hne
    have hd := hds i hi i' hi' hne
    simp only [resDistinct, Bool.not_eq_true'] at hd
    rcases norm_eq_cases e with h | h
    · have := bits_on_tieC (gs := gs) c j (2 * (w + 2) + i) (2 * (w + 2) + i') false (fun z' => by have := congrFun h z'; simp only [precomp] at this; simp [this])
      rw [this] at hd; exact absurd hd (by decide)
    · have := bits_on_tieC (gs := gs) c j (2 * (w + 2) + i) (2 * (w + 2) + i') true (fun z' => by have := congrFun h z'; simp only [precomp] at this; simp [this])
      rw [this] at hd; exact absurd hd (by decide)
  have sub : I.image φ ⊆ (((SD (w + 2) gs).image (precomp (embIns (w + 1) c j))).image norm).filter
      (fun f => ¬Triv f) := by
    intro f hf
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hf
    simp only [Finset.mem_filter, Finset.mem_image]
    refine ⟨⟨_, ⟨nodeF (w + 2) gs (2 * (w + 2) + i), ?_, rfl⟩, rfl⟩, ?_⟩
    · simp only [SD, List.mem_toFinset, List.mem_map, List.mem_range]
      exact ⟨i, hI i hi, rfl⟩
    · intro hT
      rw [triv_norm] at hT
      have hn := hnt i hi
      simp only [resNontriv, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_range] at hn
      rcases hT with ⟨b, hb⟩ | ⟨q, b, hq⟩
      · have := const_on_tieC (gs := gs) c j (2 * (w + 2) + i) b (fun z' => by have := congrFun hb z'; simpa [precomp] using this)
        rw [this] at hn; exact absurd hn.1 (by decide)
      · obtain ⟨i', k, rfl⟩ := pos_surjective q
        have hv : 2 * (j.succAbove k : Nat) + i' < 2 * (w + 2) := by omega
        have := bits_on_tieC (gs := gs) c j (2 * (w + 2) + i) (2 * (j.succAbove k : Nat) + i') b (fun z' => by
          have h1 := congrFun hq z'
          simp only [precomp] at h1
          rw [h1, nodeF_input hwf hv]
          simp only
          rw [show (2 * (j.succAbove k : Nat) + i') = 2 * ((j.succAbove k : Fin (w + 2)) : Nat) + (i' : Nat) from rfl,
            zb_pos]
          simp [embAt])
        have h2 := hn.2 _ hv
        rw [this] at h2; exact absurd h2 (by decide)
  calc I.card = (I.image φ).card := (Finset.card_image_of_injOn inj).symm
    _ ≤ _ := Finset.card_le_card sub
    _ = _ := rfl

theorem length_le_N_resC {w : Nat} {gs : List (Nat × Nat × Nat)} (hwf : WF (2 * (w + 2)) gs)
    (c : Bool) (j : Fin (w + 2)) (L : List Nat) (hnd : L.Nodup) (hI : L.all (· < gs.length) = true)
    (hnt : L.all (resNontriv (2 * (w + 2)) (evalC (2 * (w + 2)) gs) (tieMask (2 * (w + 2)) j c)) = true)
    (hds : pairOK (2 * (w + 2)) (evalC (2 * (w + 2)) gs) (tieMask (2 * (w + 2)) j c) L = true) :
    L.length ≤ N ((SD (w + 2) gs).image (precomp (embIns (w + 1) c j))) := by
  rw [← List.toFinset_card_of_nodup hnd]
  simp only [List.all_eq_true] at hI hnt
  exact card_le_N_resC hwf c j _ (fun i hi => by simpa using hI i (List.mem_toFinset.1 hi))
    (fun i hi => hnt i (List.mem_toFinset.1 hi))
    (fun i hi i' hi' => pairOK_spec hds i (List.mem_toFinset.1 hi) i' (List.mem_toFinset.1 hi'))

end SortVsCheck.CircTest
