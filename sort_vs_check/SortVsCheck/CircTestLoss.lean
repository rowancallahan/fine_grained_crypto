module

public import SortVsCheck.CircTestDer

/-!
# Bridge for class loss: restricted class counts from tables

For a well-formed gate list, a pair `j`, and a list `I` of gate indices whose restricted tables on
the tie cube (`a_j = b_j = 0`) are non-trivial (not constant, not equal up to complement to an input
table) and pairwise distinct up to complement, the restricted family has at least `|I|` classes:
`I.card ≤ N ((SD m gs).image (precomp (embAt w j)))`.
-/

@[expose] public section
namespace SortVsCheck.CircTest
open SortVsCheck
open scoped Classical

/-- Gate `i` restricted to the tie cube is non-trivial (table test). -/
def resNontriv (n : Nat) (T : Array Nat) (M i : Nat) : Bool :=
  !constOn M T[n + i]! && (List.range n).all fun v => !constOn M (T[n + i]! ^^^ T[v]!)

/-- Gates `i`, `i'` restricted to the tie cube are distinct up to complement (table test). -/
def resDistinct (n : Nat) (T : Array Nat) (M i i' : Nat) : Bool :=
  !constOn M (T[n + i]! ^^^ T[n + i']!)

theorem bits_on_tie {w : Nat} {gs : List (Nat × Nat × Nat)} (j : Fin (w + 2)) (u v : Nat) (d : Bool)
    (h : ∀ z', nodeF (w + 2) gs u (embAt w j z') = xor d (nodeF (w + 2) gs v (embAt w j z'))) :
    constOn (tieMask (2 * (w + 2)) j false)
      ((evalC (2 * (w + 2)) gs)[u]! ^^^ (evalC (2 * (w + 2)) gs)[v]!) = true := by
  apply constOn_of_bits (d := d)
  intro r hm
  rw [tieMask_testBit] at hm
  simp only [decide_eq_true_eq] at hm
  obtain ⟨hr, h0, h1⟩ := hm
  obtain ⟨z', hz⟩ := tie_rows j h0 h1
  have := h z'
  rw [hz, nodeF_table, nodeF_table, rowOf_zOf hr] at this
  rw [Nat.testBit_xor, this]
  cases d <;> simp

theorem const_on_tie {w : Nat} {gs : List (Nat × Nat × Nat)} (j : Fin (w + 2)) (u : Nat) (d : Bool)
    (h : ∀ z', nodeF (w + 2) gs u (embAt w j z') = d) :
    constOn (tieMask (2 * (w + 2)) j false) (evalC (2 * (w + 2)) gs)[u]! = true := by
  apply constOn_of_bits (d := d)
  intro r hm
  rw [tieMask_testBit] at hm
  simp only [decide_eq_true_eq] at hm
  obtain ⟨hr, h0, h1⟩ := hm
  obtain ⟨z', hz⟩ := tie_rows j h0 h1
  have := h z'
  rwa [hz, nodeF_table, rowOf_zOf hr] at this

/-- **Restricted class count from tables.** -/
theorem card_le_N_res {w : Nat} {gs : List (Nat × Nat × Nat)} (hwf : WF (2 * (w + 2)) gs)
    (j : Fin (w + 2)) (I : Finset Nat) (hI : ∀ i ∈ I, i < gs.length)
    (hnt : ∀ i ∈ I, resNontriv (2 * (w + 2)) (evalC (2 * (w + 2)) gs) (tieMask (2 * (w + 2)) j false) i = true)
    (hds : ∀ i ∈ I, ∀ i' ∈ I, i ≠ i' →
      resDistinct (2 * (w + 2)) (evalC (2 * (w + 2)) gs) (tieMask (2 * (w + 2)) j false) i i' = true) :
    I.card ≤ N ((SD (w + 2) gs).image (precomp (embAt w j))) := by
  let φ : Nat → BF (2 * (w + 1)) := fun i => norm (precomp (embAt w j) (nodeF (w + 2) gs (2 * (w + 2) + i)))
  have inj : Set.InjOn φ I := by
    intro i hi i' hi' e
    by_contra hne
    have hd := hds i hi i' hi' hne
    simp only [resDistinct, Bool.not_eq_true'] at hd
    rcases norm_eq_cases e with h | h
    · have := bits_on_tie (gs := gs) j (2 * (w + 2) + i) (2 * (w + 2) + i') false (fun z' => by have := congrFun h z'; simp only [precomp] at this; simp [this])
      rw [this] at hd; exact absurd hd (by decide)
    · have := bits_on_tie (gs := gs) j (2 * (w + 2) + i) (2 * (w + 2) + i') true (fun z' => by have := congrFun h z'; simp only [precomp] at this; simp [this])
      rw [this] at hd; exact absurd hd (by decide)
  have sub : I.image φ ⊆ (((SD (w + 2) gs).image (precomp (embAt w j))).image norm).filter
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
      · have := const_on_tie (gs := gs) j (2 * (w + 2) + i) b (fun z' => by have := congrFun hb z'; simpa [precomp] using this)
        rw [this] at hn; exact absurd hn.1 (by decide)
      · obtain ⟨i', k, rfl⟩ := pos_surjective q
        have hv : 2 * (j.succAbove k : Nat) + i' < 2 * (w + 2) := by omega
        have := bits_on_tie (gs := gs) j (2 * (w + 2) + i) (2 * (j.succAbove k : Nat) + i') b (fun z' => by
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

theorem N_SD_le (m : Nat) (gs : List (Nat × Nat × Nat)) : N (SD m gs) ≤ gs.length :=
  (N_le_card _).trans ((List.toFinset_card_le _).trans (by simp))

/-- Pairwise table distinctness of a list of gate indices. -/
def pairOK (n : Nat) (T : Array Nat) (M : Nat) : List Nat → Bool
  | [] => true
  | i :: L => L.all (fun i' => resDistinct n T M i i') && pairOK n T M L

theorem resDistinct_comm (n : Nat) (T : Array Nat) (M i i' : Nat) :
    resDistinct n T M i i' = resDistinct n T M i' i := by
  simp only [resDistinct, Nat.xor_comm]

theorem pairOK_spec {n : Nat} {T : Array Nat} {M : Nat} :
    ∀ {L : List Nat}, pairOK n T M L = true → ∀ i ∈ L, ∀ i' ∈ L, i ≠ i' → resDistinct n T M i i' = true
  | [], _ => by simp
  | a :: L, h => by
    simp only [pairOK, Bool.and_eq_true, List.all_eq_true] at h
    intro i hi i' hi' hne
    simp only [List.mem_cons] at hi hi'
    rcases hi with rfl | hi <;> rcases hi' with rfl | hi'
    · exact absurd rfl hne
    · exact h.1 _ hi'
    · rw [resDistinct_comm]; exact h.1 _ hi
    · exact pairOK_spec h.2 i hi i' hi' hne

/-- **Restricted class count from a checked list of representatives.** -/
theorem length_le_N_res {w : Nat} {gs : List (Nat × Nat × Nat)} (hwf : WF (2 * (w + 2)) gs)
    (j : Fin (w + 2)) (L : List Nat) (hnd : L.Nodup) (hI : L.all (· < gs.length) = true)
    (hnt : L.all (resNontriv (2 * (w + 2)) (evalC (2 * (w + 2)) gs) (tieMask (2 * (w + 2)) j false)) = true)
    (hds : pairOK (2 * (w + 2)) (evalC (2 * (w + 2)) gs) (tieMask (2 * (w + 2)) j false) L = true) :
    L.length ≤ N ((SD (w + 2) gs).image (precomp (embAt w j))) := by
  rw [← List.toFinset_card_of_nodup hnd]
  simp only [List.all_eq_true] at hI hnt
  exact card_le_N_res hwf j _ (fun i hi => by simpa using hI i (List.mem_toFinset.1 hi))
    (fun i hi => hnt i (List.mem_toFinset.1 hi))
    (fun i hi i' hi' => pairOK_spec hds i (List.mem_toFinset.1 hi) i' (List.mem_toFinset.1 hi'))

end SortVsCheck.CircTest
