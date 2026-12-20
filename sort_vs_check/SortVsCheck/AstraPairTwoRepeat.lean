module

public import SortVsCheck.AstraPairTwoRepeatFinish
public import SortVsCheck.AstraPairInside

@[expose] public section

namespace SortVsCheck
open scoped Classical

/-- One shared formula cone read at most twice cannot compute the
canonical nested majority with precisely two repeated raw inputs. -/
theorem canonicalTwoPair_two_repeats_impossible
    (H : PairFormula (Fin 5)) (F : PairFormula (Option (Fin 5)))
    {x s : Fin 5} (hxs : x ≠ s)
    (hnt : ¬Triv (fun z => H.eval z)) (hcut : F.reads none ≤ 2)
    (hraw : ∀ i, H.reads i + F.reads (some i) = if i = x ∨ i = s then 2 else 1)
    (hcompute : ∀ z : Fin 5 → Bool,
      F.eval (fun i => i.elim (H.eval z) z) = canonicalTwoPair z) : False := by
  have hle (i : Fin 5) : H.reads i + F.reads (some i) ≤ 2 :=
    (hraw i).trans_le (by split <;> omega)
  have hsingle (i : Fin 5) (hx : i ≠ x) (hs : i ≠ s) :
      H.reads i + F.reads (some i) = 1 := by simpa [hx,hs] using hraw i
  have inside (p q : Fin 5) (hpq : p ≠ q)
      (hpF : F.reads (some p) = 0) (hqF : F.reads (some q) = 0)
      (hpH : H.reads p = 1) (hqH : H.reads q = 1) : False := by
    let E := Finset.univ.filter (fun i : Fin 5 => 0 < F.reads (some i))
    let D (z : Fin 5 → Bool) (b : Bool) := F.eval (fun i => i.elim b z)
    have hsupp (z w : Fin 5 → Bool) (he : ∀ i ∈ E, z i = w i) : D z = D w := by
      funext b
      apply F.eval_eq_of_agree_reads
      intro i hi
      cases i with
      | none => rfl
      | some j => exact he j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
    have hbud (i : Fin 5) : H.reads i + (if i ∈ E then 1 else 0) ≤ 2 := by
      have hh := hle i
      by_cases hi : i ∈ E
      · have hpos := (Finset.mem_filter.mp hi).2
        simp [hi]
        omega
      · simp [hi]
        omega
    exact canonicalTwoPair_inside_cone_no_two_single_reads H E D hsupp hcompute hbud
      hpq (by simp [E,hpF]) (by simp [E,hqF]) hpH hqH
  let R := ((Finset.univ : Finset (Fin 5)).erase x).erase s
  have hR : R.card = 3 := by
    dsimp [R]
    rw [Finset.card_erase_of_mem,Finset.card_erase_of_mem]
    · decide
    · exact Finset.mem_univ _
    · simp [hxs.symm]
  have hmem (i : Fin 5) : i ∈ R ↔ i ≠ x ∧ i ≠ s := by simp [R,and_comm]
  obtain ⟨p,hpR,q,hqR,hpq⟩ := Finset.one_lt_card.mp (show 1 < R.card by omega)
  have hqR' : q ∈ R.erase p := Finset.mem_erase.mpr ⟨hpq.symm,hqR⟩
  have hcard : ((R.erase p).erase q).card = 1 := by
    rw [Finset.card_erase_of_mem hqR',Finset.card_erase_of_mem hpR,hR]
  have hex : ((R.erase p).erase q).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u,hu⟩ := hex
  obtain ⟨huq,huR'⟩ := Finset.mem_erase.mp hu
  obtain ⟨hup,huR⟩ := Finset.mem_erase.mp huR'
  obtain ⟨hpx,hps⟩ := (hmem p).mp hpR
  obtain ⟨hqx,hqs⟩ := (hmem q).mp hqR
  obtain ⟨hux,hus⟩ := (hmem u).mp huR
  have hp := hsingle p hpx hps
  have hq := hsingle q hqx hqs
  have hu := hsingle u hux hus
  by_cases hpH : H.reads p = 0 <;> by_cases hqH : H.reads q = 0 <;> by_cases huH : H.reads u = 0
  · by_cases hn : ¬(p.val < 2 ∧ q.val < 2)
    · exact canonicalTwoPair_no_two_repeat_all_outside H F hpq hpx hps hup.symm
        hqx hqs huq.symm hxs hux.symm hus.symm hn hnt hcut hle hpH hqH huH
        (by omega) (by omega) (by omega) hcompute
    · have hnu : ¬(p.val < 2 ∧ u.val < 2) := by
        have hpq' : p.val ≠ q.val := fun h => hpq (Fin.ext h)
        have hup' : u.val ≠ p.val := fun h => hup (Fin.ext h)
        have huq' : u.val ≠ q.val := fun h => huq (Fin.ext h)
        push Not at hn ⊢
        omega
      exact canonicalTwoPair_no_two_repeat_all_outside H F hup.symm hpx hps hpq
        hux hus huq hxs hqx.symm hqs.symm hnu hnt hcut hle hpH huH hqH
        (by omega) (by omega) (by omega) hcompute
  · exact canonicalTwoPair_no_two_repeat_inside_single H F hcut hle hcompute hpq
      hpx hps hup.symm hqx hqs huq.symm hxs hux.symm hus.symm hpH hqH
      (by omega) (by omega) (by omega)
  · exact canonicalTwoPair_no_two_repeat_inside_single H F hcut hle hcompute hup.symm
      hpx hps hpq hux hus huq hxs hqx.symm hqs.symm hpH huH
      (by omega) (by omega) (by omega)
  · exact inside q u huq.symm (by omega) (by omega) (by omega) (by omega)
  · exact canonicalTwoPair_no_two_repeat_inside_single H F hcut hle hcompute huq.symm
      hqx hqs hpq.symm hux hus hup hxs hpx.symm hps.symm hqH huH
      (by omega) (by omega) (by omega)
  · exact inside p u hup.symm (by omega) (by omega) (by omega) (by omega)
  · exact inside p q hpq (by omega) (by omega) (by omega) (by omega)
  · exact inside p q hpq (by omega) (by omega) (by omega) (by omega)

end SortVsCheck
