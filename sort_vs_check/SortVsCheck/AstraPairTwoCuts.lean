module

public import SortVsCheck.AstraPairOutsideBridge
public import SortVsCheck.AstraPairXorInside

@[expose] public section

namespace SortVsCheck
open scoped Classical

/-- No composition of the two formula cones can compute the canonical
chain with one remaining raw read per input after a signed XOR cut. -/
theorem canonicalTwoPair_two_cuts_impossible
    (J : PairFormula (Option (Fin 5))) (F : PairFormula (Option (Option (Fin 5))))
    {x s : Fin 5} (hxs : x ≠ s) (hJ : F.reads none ≤ 2)
    (hraw : ∀ i, J.reads (some i) + F.reads (some (some i)) = if i = s then 0 else 1)
    (k : Bool)
    (hcompute : ∀ z : Fin 5 → Bool,
      let H := xor k (xor (z x) (z s))
      let w : Option (Fin 5) → Bool := fun i => i.elim H z
      F.eval (fun i => i.elim (J.eval w) w) = canonicalTwoPair z) : False := by
  let R := ((Finset.univ : Finset (Fin 5)).erase x).erase s
  let A := R.filter (fun i => J.reads (some i) = 1)
  let B := R.filter (fun i => J.reads (some i) ≠ 1)
  have hR : R.card = 3 := by
    dsimp [R]
    rw [Finset.card_erase_of_mem,Finset.card_erase_of_mem]
    · decide
    · exact Finset.mem_univ _
    · simp [hxs.symm]
  have hcard : A.card + B.card = R.card := Finset.card_filter_add_card_filter_not _
  have hRmem (i : Fin 5) : i ∈ R ↔ i ≠ x ∧ i ≠ s := by
    simp [R,and_comm]
  have hs0 := hraw s
  simp at hs0
  have hle (i : Fin 5) : J.reads (some i) + F.reads (some (some i)) ≤ 1 :=
    (hraw i).trans_le (by split <;> omega)
  by_cases ha : 1 < A.card
  · obtain ⟨p,hpA,q,hqA,hpq⟩ := Finset.one_lt_card.mp ha
    obtain ⟨hpR,hp⟩ := Finset.mem_filter.mp hpA
    obtain ⟨hqR,hq⟩ := Finset.mem_filter.mp hqA
    obtain ⟨hpx,hps⟩ := (hRmem p).mp hpR
    obtain ⟨hqx,hqs⟩ := (hRmem q).mp hqR
    let E := Finset.univ.filter (fun i : Fin 5 => 0 < F.reads (some (some i)))
    let D (z : Fin 5 → Bool) (b : Bool) :=
      F.eval (fun i => i.elim b (fun j => j.elim (xor k (xor (z x) (z s))) z))
    have hD z w (he : ∀ i ∈ E, z i = w i)
        (hh : xor k (xor (z x) (z s)) = xor k (xor (w x) (w s))) : D z = D w := by
      funext b
      apply F.eval_eq_of_agree_reads
      intro i hi
      cases i with
      | none => rfl
      | some a =>
        cases a with
        | none => exact hh
        | some j => exact he j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
    have hpE : p ∉ E := by
      intro he
      have hh := (Finset.mem_filter.mp he).2
      have := hle p
      omega
    have hqE : q ∉ E := by
      intro he
      have hh := (Finset.mem_filter.mp he).2
      have := hle q
      omega
    have hsE : s ∉ E := by
      intro he
      have hh := (Finset.mem_filter.mp he).2
      omega
    have hbudget (i : Fin 5) : J.reads (some i) + (if i ∈ E then 1 else 0) ≤ 1 := by
      have hh := hle i
      by_cases he : i ∈ E
      · have hpos := (Finset.mem_filter.mp he).2
        simp [he]
        omega
      · simp [he]
        omega
    exact canonicalTwoPair_xor_cut_inside J k hpx hqx hps hqs hpq hp hq E D hpE hqE
      hsE (by omega) hbudget hD hcompute
  · have hb : 1 < B.card := by omega
    obtain ⟨p,hpB,q,hqB,hpq⟩ := Finset.one_lt_card.mp hb
    obtain ⟨hpR,hp⟩ := Finset.mem_filter.mp hpB
    obtain ⟨hqR,hq⟩ := Finset.mem_filter.mp hqB
    obtain ⟨hpx,hps⟩ := (hRmem p).mp hpR
    obtain ⟨hqx,hqs⟩ := (hRmem q).mp hqR
    have hpF : F.reads (some (some p)) = 1 := by have hh := hraw p; simp [hps] at hh; omega
    have hqF : F.reads (some (some q)) = 1 := by have hh := hraw q; simp [hqs] at hh; omega
    have hqR' : q ∈ R.erase p := Finset.mem_erase.mpr ⟨hpq.symm,hqR⟩
    have hcard' : ((R.erase p).erase q).card = 1 := by
      rw [Finset.card_erase_of_mem hqR',Finset.card_erase_of_mem hpR,hR]
    have hne : ((R.erase p).erase q).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨u,hu⟩ := hne
    obtain ⟨huq,hu⟩ := Finset.mem_erase.mp hu
    obtain ⟨hup,hu⟩ := Finset.mem_erase.mp hu
    obtain ⟨hux,hus⟩ := (hRmem u).mp hu
    exact canonicalTwoPair_outside_formula_impossible J F hpq hpx hps hup.symm hqx hqs
      huq.symm hxs hux.symm hus.symm hpF hqF hJ (by omega) hle k hcompute

end SortVsCheck
