module

public import SortVsCheck.AstraPairOneCut
public import SortVsCheck.AstraPairOneRepeat
public import SortVsCheck.AstraPairRepeat
public import SortVsCheck.AstraPairCircuit

@[expose] public section
namespace SortVsCheck
open scoped Classical
namespace PairWiring
variable {L : List (BF 5)} (W : PairWiring L) {o : Fin L.length}
  {A : Finset (Fin L.length)}

def twoLabel (g h : BF 5) : Option (Option (Fin 5)) → Labels 5
  | none => .inr h
  | some i => oneLabel g i

theorem twoLabel_inj {g h : BF 5} (hne : g ≠ h) : Function.Injective (twoLabel g h) := by
  rintro (_ | (_ | a)) (_ | (_ | b)) <;> simp [twoLabel,oneLabel,hne,Ne.symm hne]

theorem two_cut_false (ha : W.ClosedAt o A) (hn : L.Nodup)
    (ho : L.get o = canonicalTwoPair) (ht : ∀ f ∈ L, ¬Triv f)
    {j k : Fin L.length} (hj : j ∈ A) (hk : k ∈ A) (hjk : j.val < k.val) (hko : k.val < o.val)
    (hs : ∀ l ∈ A \ {j,k,o}, W.uses A (.inr (L.get l)) = 1)
    (hc : W.uses A (.inr (L.get k)) ≤ 2)
    (x : Fin 5) (hx : ∀ t, W.uses A (.inl t) = if t = x then 2 else 1) : False := by
  have njk : j ≠ k := by omega
  have njo : j ≠ o := by omega
  have nko : k ≠ o := by omega
  have sub : ({j,k,o} : Finset _) ⊆ A :=
    Finset.insert_subset hj (Finset.insert_subset hk (Finset.singleton_subset_iff.mpr ha.1))
  obtain ⟨G,ev,supp,bal⟩ := W.extract_balance ha hn sub hs
  have raw (a : Labels 5) (hr : 0 < (G j).reads a) : ∃ b : Fin 5, Sum.inl b = a := by
    cases a with
    | inl t => exact ⟨t,rfl⟩
    | inr g =>
      obtain ⟨l,hl,hlt,_⟩ := supp j g hr
      simp only [Finset.mem_insert,Finset.mem_singleton] at hl
      rcases hl with rfl | rfl | rfl <;> omega
  obtain ⟨H,rh,eh⟩ := (G j).restrict_labels Sum.inl Sum.inl_injective raw
  have eq : (fun z => H.eval z) = L.get j := by
    funext z
    exact (eh (fun p => pairParentVal p z) z (fun _ => rfl)).trans (ev j z)
  have mid (a : Labels 5) (hr : 0 < (G k).reads a) : ∃ b, oneLabel (L.get j) b = a := by
    cases a with
    | inl t => exact ⟨some t,rfl⟩
    | inr g =>
      obtain ⟨l,hl,hlt,rfl⟩ := supp k g hr
      simp only [Finset.mem_insert,Finset.mem_singleton] at hl
      rcases hl with rfl | rfl | rfl
      · exact ⟨none,rfl⟩
      · omega
      · omega
  obtain ⟨J,rj,ej⟩ := (G k).restrict_labels _ (oneLabel_inj _) mid
  have cover (a : Labels 5) (hr : 0 < (G o).reads a) :
      ∃ b, twoLabel (L.get j) (L.get k) b = a := by
    cases a with
    | inl t => exact ⟨some (some t),rfl⟩
    | inr g =>
      obtain ⟨l,hl,hlt,rfl⟩ := supp o g hr
      simp only [Finset.mem_insert,Finset.mem_singleton] at hl
      rcases hl with rfl | rfl | rfl
      · exact ⟨some none,rfl⟩
      · exact ⟨none,rfl⟩
      · omega
  obtain ⟨F,rf,ef⟩ := (G o).restrict_labels _ (twoLabel_inj (mt hn.get_inj_iff.mp njk)) cover
  apply canonicalTwoPair_one_repeat_two_cones_impossible H J F x
  · rw [eq]; exact ht _ (List.get_mem _ _)
  · rw [rf]
    have h := bal (.inr (L.get k))
    simp only [Finset.sum_insert (by simp [njk,njo] : j ∉ ({k,o} : Finset _)),
      Finset.sum_insert (by simp [nko] : k ∉ ({o} : Finset _)),Finset.sum_singleton] at h
    simp only [twoLabel]
    split at h <;> omega
  · intro t
    rw [rh,rj,rf,← hx]
    simpa [njk,njo,nko,twoLabel,oneLabel,add_assoc] using bal (.inl t)
  · intro z
    let w : Option (Fin 5) → Bool := fun i => i.elim (H.eval z) z
    have em : J.eval w = L.get k z := by
      refine (ej (fun p => pairParentVal p z) w ?_).trans (ev k z)
      intro b; cases b
      · exact congrFun eq z
      · rfl
    refine (ef (fun p => pairParentVal p z) (fun i => i.elim (J.eval w) w) ?_).trans
      ((ev o z).trans (congrFun ho z))
    rintro (_ | (_ | b))
    · exact em
    · exact congrFun eq z
    · rfl

theorem seven_impossible (ha : W.ClosedAt o A) (ho : L.get o = canonicalTwoPair)
    (hn : L.Nodup) (hlen : L.length ≤ 7) (ht : ∀ f ∈ L, ¬Triv f)
    (hl : ∀ j ∈ A, j ≠ o → ∃ i ∈ A, i ∈ W.users (.inr (L.get j)))
    (hu : ∀ t, (W.users (.inl t)).card ≤ 2) : False := by
  obtain ⟨_,_,_,x,_,hx⟩ := W.first_gate_repeat ha ho
  have card := W.at_most_one_repeat ha ho hn hlen ht hl hu
  have raw (t) : W.uses A (.inl t) = if t = x then 2 else 1 := by
    have := W.live_input_bounds ha ho hu t
    split
    · subst t; omega
    · have small : ¬2 ≤ W.uses A (.inl t) := fun h =>
        ‹t ≠ x› (Finset.card_le_one.mp card t
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩) x
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩))
      omega
  have pos (l) (h : l ∈ A) (ne : l ≠ o) : 0 < W.uses A (.inr (L.get l)) := by
    obtain ⟨i,hi,he⟩ := hl l h ne
    exact Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,he⟩⟩
  have two (j k : Fin L.length) (hj : j ∈ A) (hk : k ∈ A)
      (hjk : j.val < k.val) (hko : k ≠ o)
      (hj2 : 2 ≤ W.uses A (.inr (L.get j))) (hk2 : 2 ≤ W.uses A (.inr (L.get k))) :
      False := by
    let extra (l : Fin L.length) := W.uses A (.inr (L.get l)) - 1
    have hb := W.shared_excess_le_two ha ho hn hlen hl
    change (∑ l ∈ A, extra l) ≤ 2 at hb
    have hk' : k ∈ A.erase j := Finset.mem_erase.mpr ⟨by omega,hk⟩
    rw [← Finset.sum_erase_add _ extra hj,← Finset.sum_erase_add _ extra hk'] at hb
    change (∑ l ∈ (A.erase j).erase k, extra l) + (W.uses A (.inr (L.get k)) - 1) +
      (W.uses A (.inr (L.get j)) - 1) ≤ 2 at hb
    refine W.two_cut_false ha hn ho ht hj hk hjk (W.before_output ha hn hl hk hko)
      ?_ (by omega) x raw
    intro l h
    simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton,not_or] at h
    have hp := pos l h.1 h.2.2.2
    have hm : l ∈ (A.erase j).erase k :=
      Finset.mem_erase.mpr ⟨h.2.2.1,Finset.mem_erase.mpr ⟨h.2.1,h.1⟩⟩
    have le := Finset.single_le_sum (f := extra) (fun _ _ => Nat.zero_le _) hm
    change W.uses A (.inr (L.get l)) - 1 ≤ ∑ i ∈ (A.erase j).erase k, extra i at le
    omega
  obtain ⟨j,hj,hjo,hj2⟩ := W.shared_gate_exists ha ho hn hlen hl hu
  have single (k) (h : k ∈ A \ ({j,o} : Finset _)) : W.uses A (.inr (L.get k)) = 1 := by
    simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton,not_or] at h
    have hp := pos k h.1 h.2.2
    by_contra ne
    have hk2 : 2 ≤ W.uses A (.inr (L.get k)) := by omega
    rcases lt_or_gt_of_ne h.2.1 with lt | gt
    · exact two k j h.1 hj lt hjo hk2 hj2
    · exact two j k hj h.1 gt h.2.2 hj2 hk2
  obtain ⟨H,J,eq,_,counts,comp⟩ := W.one_cut ha hn hj (W.before_output ha hn hl hj hjo) single
  -- With only one shared gate the second formula is already the output.
  apply canonicalTwoPair_one_repeat_two_cones_impossible H J (.leaf none) x
  · rw [eq]; exact ht _ (List.get_mem _ _)
  · simp [PairFormula.reads]
  · intro t; simp [PairFormula.reads,counts,raw]
  · rw [ho] at comp; exact comp

end PairWiring

theorem canonicalTwoPair_lower {S : Finset (BF 5)} (hs : SL S)
    (hw : IsWire S canonicalTwoPair) : 8 ≤ N S := by
  by_contra h
  obtain ⟨L,W,hlen,hm,hn,ht,hu⟩ := canonicalTwoPair_wiring hs hw (by omega)
  obtain ⟨o,ho⟩ := List.mem_iff_get.mp hm
  obtain ⟨A,ha,hl⟩ := W.exists_live o
  exact W.seven_impossible ha ho (List.Nodup.of_map norm hn) hlen ht hl (fun t => (hu t).2)

theorem cmp_size_ge_three_mul {w : ℕ} (hw : 3 ≤ w)
    (C : Cslib.Circuits.Circuit (Cslib.Circuits.fullSignature 2 Bool) (2*w) 1)
    (hC : ComputesLE w C) : 3*w ≤ C.size :=
  cmp_size_ge_three_of_canonical canonicalTwoPair_lower hw C hC

end SortVsCheck
