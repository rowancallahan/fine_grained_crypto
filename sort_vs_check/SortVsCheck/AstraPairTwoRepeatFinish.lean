module

public import SortVsCheck.AstraPairTwoRepeatOutside

@[expose] public section

namespace SortVsCheck
open scoped Classical BigOperators

/-- The two-repeat configuration is impossible when all three single-read
coordinates lie outside the shared formula cone. -/
theorem canonicalTwoPair_no_two_repeat_all_outside
    (H : PairFormula (Fin 5)) (F : PairFormula (Option (Fin 5)))
    {x s p q u : Fin 5} (hpq : p ≠ q)
    (hpx : p ≠ x) (hps : p ≠ s) (hpu : p ≠ u)
    (hqx : q ≠ x) (hqs : q ≠ s) (hqu : q ≠ u)
    (hxs : x ≠ s) (hxu : x ≠ u) (hsu : s ≠ u)
    (hn : ¬(p.val < 2 ∧ q.val < 2))
    (hHt : ¬Triv (fun z => H.eval z))
    (hcut : F.reads none ≤ 2)
    (hraw : ∀ i, H.reads i + F.reads (some i) ≤ 2)
    (hHp : H.reads p = 0) (hHq : H.reads q = 0) (hHu : H.reads u = 0)
    (hFp : F.reads (some p) = 1) (hFq : F.reads (some q) = 1)
    (hFu : F.reads (some u) = 1)
    (hcompute : ∀ z : Fin 5 → Bool,
      F.eval (fun i => i.elim (H.eval z) z) = canonicalTwoPair z) : False := by
  have cover : ({p,q,x,s,u} : Finset (Fin 5)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · decide
    all_goals simp [hpq,hpx,hps,hpu,hqx,hqs,hqu,hxs,hxu,hsu]
  have allRaw (i : Fin 5) : i = p ∨ i = q ∨ i = x ∨ i = s ∨ i = u := by
    have hi : i ∈ ({p,q,x,s,u} : Finset (Fin 5)) := by rw [cover]; exact Finset.mem_univ _
    simpa using hi
  have hH (i : Fin 5) (hx : i ≠ x) (hs : i ≠ s) : H.reads i = 0 := by
    rcases allRaw i with rfl | rfl | rfl | rfl | rfl
    · exact hHp
    · exact hHq
    · contradiction
    · contradiction
    · exact hHu
  obtain ⟨k,hxor⟩ := canonicalTwoPair_two_repeat_cut_xor H F hpq hpx hps hqx hqs
    hxs hn hH hHt hcut hraw hFp hFq hcompute
  have hpos (i : Fin 5) (hi : i = x ∨ i = s) : 0 < H.reads i := by
    by_contra hn'
    have he : H.eval (fun _ => false) = H.eval (fun j => decide (j = i)) := by
      apply H.eval_eq_of_agree_reads
      intro j hj
      have hji : j ≠ i := by rintro rfl; omega
      simp [hji]
    rw [hxor,hxor] at he
    rcases hi with rfl | rfl <;> simp [hxs,hxs.symm] at he
  have hpx' := hpos x (Or.inl rfl)
  have hps' := hpos s (Or.inr rfl)
  have hx' := hraw x
  have hs' := hraw s
  have hle (i : Fin 5) : F.reads (some i) ≤ 1 := by
    rcases allRaw i with rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · omega
    · omega
    · omega
  rcases canonicalTwoPair_outside_rows hpq hpx hps hpu hqx hqs hqu hxs hxu hsu with
    ⟨z,hw⟩ | ⟨z,w,hw,hcut',hbadcut,hzero⟩
  · have hs' := canonicalTwoPair_toggler_splits H F hcut hraw hcompute hpq hpu hqu
      hHp hHq hFp hFq z (by
        intro a b c
        convert hw a b c using 1
        congr 1
        funext i
        simp [pairProbeRow,upd,Function.update_apply])
    omega
  · let enc (r : Fin 5 → Bool) (i : Option (Fin 5)) := i.elim (H.eval r) r
    let rows := enc ∘ z
    let bad := enc w
    have hHfixed : rows false none = rows true none := by
      change H.eval (z false) = H.eval (z true)
      simp [hxor,hcut']
    have hbadH : bad none = rows false none := by
      change H.eval w = H.eval (z false)
      simp [hxor,hbadcut]
    have hprobe (r : Fin 5 → Bool) (a b : Bool) :
        F.eval (fun i => if i = some p then a else if i = some q then b else enc r i) =
          canonicalTwoPair (pairProbeRow p q r a b) := by
      let v := pairProbeRow p q r a b
      have hh : H.eval v = H.eval r := by
        simp [hxor,v,pairProbeRow,hpx.symm,hps.symm,hqx.symm,hqs.symm]
      have he : (fun i => if i = some p then a else if i = some q then b else enc r i) =
          fun i => i.elim (H.eval v) v := by
        funext i
        cases i <;> simp [enc,v,pairProbeRow,hh]
      rw [he,hcompute]
    have hw' (c a b : Bool) :
        F.eval (fun i => if i = some p then a else if i = some q then b else rows c i) =
          if c then a || b else a && b := (hprobe (z c) a b).trans (hw a b c)
    let T := Finset.univ.filter (fun i : Option (Fin 5) =>
      i ≠ some p ∧ i ≠ some q ∧ rows false i ≠ rows true i)
    let S : Finset (Option (Fin 5)) := {some x,some s,some u}
    have hsub : T ⊆ S := by
      intro i hi
      obtain ⟨hip,hiq,hne⟩ := (Finset.mem_filter.mp hi).2
      cases i with
      | none => exact (hne hHfixed).elim
      | some j =>
        rcases allRaw j with rfl | rfl | rfl | rfl | rfl <;> simp_all [S]
    have hS : S.card = 3 := by
      dsimp [S]
      rw [Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,Finset.card_singleton]
      all_goals simp [hxs,hxu,hsu]
    have hread : (∑ i ∈ T, F.reads i) ≤ T.card := by
      calc
        _ ≤ ∑ _i ∈ T, 1 := by
          apply Finset.sum_le_sum
          intro i hi
          cases i with
          | none => have := (Finset.mem_filter.mp hi).2.2.2; exact (this hHfixed).elim
          | some j => exact hle j
        _ = T.card := by simp
    have hlo := F.and_or_rows_changed_reads (p := some p) (q := some q)
      (by simpa using hpq) hFp hFq rows (fun _ b => b) hw'
    change 3 ≤ (∑ i ∈ T, F.reads i) + _ at hlo
    simp at hlo
    have hcard := Finset.card_le_card hsub
    have hTS : T = S := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hbgt : (∑ i ∈ T, F.reads i) ≤ 3 := by omega
    have hc := F.and_or_rows_region_coverage (p := some p) (q := some q)
      (by simpa using hpq) hFp hFq rows hw' hbgt bad (by
        intro i hip hiq hid
        have he : ∃ c, bad i = rows c i := by
          by_cases hf : bad i = rows false i
          · exact ⟨false,hf⟩
          · refine ⟨true,?_⟩
            cases h₀ : rows false i <;> cases h₁ : rows true i <;>
              cases h₂ : bad i <;> simp_all
        obtain ⟨c,hc⟩ := he
        refine ⟨c,hc,?_⟩
        intro j hjp hjq hj
        have hjnone : j = none := by
          cases j with
          | none => rfl
          | some j =>
            have hm : some j ∈ S := by
              rcases allRaw j with rfl | rfl | rfl | rfl | rfl <;> simp_all [S]
            have ht : some j ∈ T := hTS.symm ▸ hm
            exact ((Finset.mem_filter.mp ht).2.2.2 hj).elim
        subst j
        cases c
        · exact hbadH
        · exact hbadH.trans hHfixed)
    have hz : boolMixed (fun a b => F.eval
        (fun i => if i = some p then a else if i = some q then b else bad i)) = false := by
      simpa only [bad,hprobe] using hzero
    rw [hz] at hc
    contradiction

end SortVsCheck
