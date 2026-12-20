module

public import SortVsCheck.AstraPairBalance
public import SortVsCheck.AstraPairRestrict

@[expose] public section
namespace SortVsCheck.PairWiring
open scoped Classical
variable {L : List (BF 5)} (W : PairWiring L) {o : Fin L.length}
  {A : Finset (Fin L.length)}

noncomputable def repeatedInputs (A : Finset (Fin L.length)) :=
  Finset.univ.filter fun t => 2 ≤ W.uses A (.inl t)

theorem live_input_bounds (ha : W.ClosedAt o A) (ho : L.get o = canonicalTwoPair)
    (hu : ∀ t, (W.users (.inl t)).card ≤ 2) (t : Fin 5) :
    1 ≤ W.uses A (.inl t) ∧ W.uses A (.inl t) ≤ 2 := by
  obtain ⟨i,hi,he⟩ := W.live_raw ha (t := t) (by rw [ho]; exact canonicalTwoPair_essential t)
  exact ⟨Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,he⟩⟩,
    (Finset.card_le_card (fun _ h => (Finset.mem_filter.mp h).2)).trans (hu t)⟩

theorem repeat_budget (ha : W.ClosedAt o A) (ho : L.get o = canonicalTwoPair)
    (hn : L.Nodup) (hlen : L.length ≤ 7)
    (hl : ∀ j ∈ A, j ≠ o → ∃ i ∈ A, i ∈ W.users (.inr (L.get j))) :
    (W.repeatedInputs A).card + (∑ j ∈ A, (W.uses A (.inr (L.get j)) - 1)) ≤ 3 := by
  have hb := W.live_budget ha hn hl (fun t => by rw [ho]; exact canonicalTwoPair_essential t)
  have hc : A.card ≤ L.length := by simpa using Finset.card_le_univ A
  have hr : (W.repeatedInputs A).card ≤ ∑ t : Fin 5, (W.uses A (.inl t) - 1) := by
    unfold repeatedInputs
    rw [← Nat.cast_id (Finset.univ.filter (fun t => 2 ≤ W.uses A (.inl t))).card,
      ← Finset.sum_boole]
    apply Finset.sum_le_sum
    intro i _
    split <;> omega
  omega

theorem shared_gate_exists (ha : W.ClosedAt o A) (ho : L.get o = canonicalTwoPair)
    (hn : L.Nodup) (hlen : L.length ≤ 7)
    (hl : ∀ j ∈ A, j ≠ o → ∃ i ∈ A, i ∈ W.users (.inr (L.get j)))
    (hu : ∀ t, (W.users (.inl t)).card ≤ 2) :
    ∃ j ∈ A, j ≠ o ∧ 2 ≤ W.uses A (.inr (L.get j)) := by
  by_contra h
  have single (j) (hj : j ∈ A \ ({o} : Finset (Fin L.length))) :
      W.uses A (.inr (L.get j)) = 1 := by
    obtain ⟨hj,he⟩ := Finset.mem_sdiff.mp hj
    have hjo := mt Finset.mem_singleton.mpr he
    obtain ⟨i,hi,he'⟩ := hl j hj hjo
    have pos : 0 < W.uses A (.inr (L.get j)) :=
      Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,he'⟩⟩
    have small : ¬2 ≤ W.uses A (.inr (L.get j)) := fun hh => h ⟨j,hj,hjo,hh⟩
    omega
  obtain ⟨G,ev,supp,bal⟩ := W.extract_balance ha hn (Finset.singleton_subset_iff.mpr ha.1) single
  have raw (a : Labels 5) (hr : 0 < (G o).reads a) : ∃ b : Fin 5, Sum.inl b = a := by
    cases a with
    | inl t => exact ⟨t,rfl⟩
    | inr g =>
      obtain ⟨j,hj,hlt,_⟩ := supp o g hr
      rw [Finset.mem_singleton.mp hj] at hlt
      exact (lt_irrefl _ hlt).elim
  obtain ⟨F,reads,eval⟩ := (G o).restrict_labels Sum.inl Sum.inl_injective raw
  have comp (z) : F.eval z = canonicalTwoPair z := by
    rw [eval (fun p => pairParentVal p z) z (fun _ => rfl),ev,ho]
  have count (t) : F.reads t = W.uses A (.inl t) := by
    rw [reads]; simpa using bal (.inl t)
  have hb := W.repeat_budget ha ho hn hlen hl
  have card : 1 < (W.repeatedInputs A)ᶜ.card := by
    rw [Finset.card_compl,Fintype.card_fin]; omega
  obtain ⟨p,hp,q,hq,hpq⟩ := Finset.one_lt_card.mp card
  have once (t) (ht : t ∈ (W.repeatedInputs A)ᶜ) : F.reads t = 1 := by
    have := W.live_input_bounds ha ho hu t
    simp [repeatedInputs] at ht
    rw [count]; omega
  exact canonicalTwoPair_formula_not_two_single_reads F comp
    (fun t => (count t).trans_le (W.live_input_bounds ha ho hu t).2) hpq (once p hp) (once q hq)

theorem repeated_inputs_le_two (ha : W.ClosedAt o A) (ho : L.get o = canonicalTwoPair)
    (hn : L.Nodup) (hlen : L.length ≤ 7)
    (hl : ∀ j ∈ A, j ≠ o → ∃ i ∈ A, i ∈ W.users (.inr (L.get j)))
    (hu : ∀ t, (W.users (.inl t)).card ≤ 2) :
    (W.repeatedInputs A).card ≤ 2 := by
  obtain ⟨j,hj,_,hj2⟩ := W.shared_gate_exists ha ho hn hlen hl hu
  have hb := W.repeat_budget ha ho hn hlen hl
  have he := Finset.single_le_sum (f := fun k => W.uses A (.inr (L.get k)) - 1)
    (fun _ _ => Nat.zero_le _) hj
  omega

end SortVsCheck.PairWiring
