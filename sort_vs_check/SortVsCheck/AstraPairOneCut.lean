module

public import SortVsCheck.AstraPairShared
public import SortVsCheck.AstraPairTwoRepeat

@[expose] public section
namespace SortVsCheck.PairWiring
open scoped Classical
variable {L : List (BF 5)} (W : PairWiring L) {o : Fin L.length}
  {A : Finset (Fin L.length)}

theorem before_output (ha : W.ClosedAt o A) (hn : L.Nodup)
    (hl : ∀ j ∈ A, j ≠ o → ∃ i ∈ A, i ∈ W.users (.inr (L.get j)))
    {j} (hj : j ∈ A) (hjo : j ≠ o) : j.val < o.val := by
  obtain ⟨k,hk,hm⟩ := Finset.exists_max_image A Fin.val ⟨o,ha.1⟩
  have eq : k = o := by
    by_contra h
    obtain ⟨i,hi,hu⟩ := hl k hk h
    have mem : L.get k ∈ L.take i.val := by
      rcases (Finset.mem_filter.mp hu).2 with e | e
      · have a := W.earlierL i; rw [e] at a; exact a
      · have a := W.earlierR i; rw [e] at a; exact a
    obtain ⟨n,hni,hg⟩ := exists_getElem?_of_mem_take mem
    obtain ⟨hlt,he⟩ := List.getElem?_eq_some_iff.mp hg
    have en := hn.get_inj_iff.mp (show L.get ⟨n,hlt⟩ = L.get k from he)
    have : n = k.val := congrArg Fin.val en
    have := hm i hi
    omega
  subst k
  exact lt_of_le_of_ne (hm j hj) (fun e => hjo (Fin.ext e))

def oneLabel (g : BF 5) : Option (Fin 5) → Labels 5
  | none => .inr g
  | some i => .inl i

theorem oneLabel_inj (g : BF 5) : Function.Injective (oneLabel g) := by
  intro a b; cases a <;> cases b <;> simp [oneLabel]

theorem one_cut (ha : W.ClosedAt o A) (hn : L.Nodup)
    {j : Fin L.length} (hj : j ∈ A) (hjo : j.val < o.val)
    (hs : ∀ k ∈ A \ {j,o}, W.uses A (.inr (L.get k)) = 1) :
    ∃ (H : PairFormula (Fin 5)) (F : PairFormula (Option (Fin 5))),
      (fun z => H.eval z) = L.get j ∧ F.reads none ≤ W.uses A (.inr (L.get j)) ∧
      (∀ t, H.reads t + F.reads (some t) = W.uses A (.inl t)) ∧
      ∀ z, F.eval (fun b => b.elim (H.eval z) z) = L.get o z := by
  have hne : j ≠ o := fun e => by subst j; omega
  have sub : ({j,o} : Finset _) ⊆ A := Finset.insert_subset hj (Finset.singleton_subset_iff.mpr ha.1)
  obtain ⟨G,ev,supp,bal⟩ := W.extract_balance ha hn sub hs
  have raw (a : Labels 5) (hr : 0 < (G j).reads a) : ∃ b : Fin 5, Sum.inl b = a := by
    cases a with
    | inl t => exact ⟨t,rfl⟩
    | inr g =>
      obtain ⟨k,hk,hlt,_⟩ := supp j g hr
      simp only [Finset.mem_insert,Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> omega
  obtain ⟨H,rh,eh⟩ := (G j).restrict_labels Sum.inl Sum.inl_injective raw
  have eq : (fun z => H.eval z) = L.get j := by
    funext z
    exact (eh (fun p => pairParentVal p z) z (fun _ => rfl)).trans (ev j z)
  have cover (a : Labels 5) (hr : 0 < (G o).reads a) : ∃ b, oneLabel (L.get j) b = a := by
    cases a with
    | inl t => exact ⟨some t,rfl⟩
    | inr g =>
      obtain ⟨k,hk,hlt,rfl⟩ := supp o g hr
      simp only [Finset.mem_insert,Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact ⟨none,rfl⟩
      · omega
  obtain ⟨F,rf,ef⟩ := (G o).restrict_labels _ (oneLabel_inj _) cover
  refine ⟨H,F,eq,?_,?_,?_⟩
  · rw [rf]
    have h := bal (.inr (L.get j))
    simp only [Finset.sum_insert (by simp [hne] : j ∉ ({o} : Finset _)),Finset.sum_singleton] at h
    simp only [oneLabel]
    split at h <;> omega
  · intro t
    rw [rh,rf]
    simpa [hne,oneLabel] using bal (.inl t)
  · intro z
    refine (ef (fun p => pairParentVal p z) _ ?_).trans (ev o z)
    intro b; cases b
    · exact congrFun eq z
    · rfl

theorem at_most_one_repeat (ha : W.ClosedAt o A) (ho : L.get o = canonicalTwoPair)
    (hn : L.Nodup) (hlen : L.length ≤ 7) (ht : ∀ f ∈ L, ¬Triv f)
    (hl : ∀ j ∈ A, j ≠ o → ∃ i ∈ A, i ∈ W.users (.inr (L.get j)))
    (hu : ∀ t, (W.users (.inl t)).card ≤ 2) :
    (W.repeatedInputs A).card ≤ 1 := by
  by_contra h
  have htwo : (W.repeatedInputs A).card = 2 :=
    by have := W.repeated_inputs_le_two ha ho hn hlen hl hu; omega
  obtain ⟨j,hj,hjo,hj2⟩ := W.shared_gate_exists ha ho hn hlen hl hu
  have hb := W.repeat_budget ha ho hn hlen hl
  let extra (k : Fin L.length) := W.uses A (.inr (L.get k)) - 1
  have hsum := Finset.sum_erase_add _ extra hj
  change (∑ k ∈ A.erase j, extra k) + (W.uses A (.inr (L.get j)) - 1) =
    ∑ k ∈ A, (W.uses A (.inr (L.get k)) - 1) at hsum
  have single (k) (hk : k ∈ A \ ({j,o} : Finset _)) : W.uses A (.inr (L.get k)) = 1 := by
    simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton,not_or] at hk
    obtain ⟨i,hi,he⟩ := hl k hk.1 hk.2.2
    have pos : 0 < W.uses A (.inr (L.get k)) :=
      Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,he⟩⟩
    have le := Finset.single_le_sum (f := extra) (fun _ _ => Nat.zero_le _)
      (Finset.mem_erase.mpr ⟨hk.2.1,hk.1⟩)
    change W.uses A (.inr (L.get k)) - 1 ≤ ∑ l ∈ A.erase j, extra l at le
    omega
  obtain ⟨H,F,eq,cut,raw,comp⟩ := W.one_cut ha hn hj (W.before_output ha hn hl hj hjo) single
  obtain ⟨x,s,hxs,hset⟩ := Finset.card_eq_two.mp htwo
  apply canonicalTwoPair_two_repeats_impossible H F hxs
  · rw [eq]; exact ht _ (List.get_mem _ _)
  · omega
  · intro t
    rw [raw]
    have hm : 2 ≤ W.uses A (.inl t) ↔ t = x ∨ t = s := by
      have e := Finset.ext_iff.mp hset t
      simpa [repeatedInputs] using e
    have := W.live_input_bounds ha ho hu t
    split
    · have := hm.mpr ‹t = x ∨ t = s›; omega
    · have := mt hm.mp ‹¬ (t = x ∨ t = s)›; omega
  · rw [ho] at comp; exact comp

end SortVsCheck.PairWiring
