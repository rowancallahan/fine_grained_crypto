module

public import SortVsCheck.AstraPairTwoRepeatInside

@[expose] public section

namespace SortVsCheck
open scoped Classical BigOperators

/-- With two single-read outside probes, a majority witness must toggle
the shared cut output as well as the witness input. -/
theorem canonicalTwoPair_witness_toggles_cut
    (H : PairFormula (Fin 5)) (F : PairFormula (Option (Fin 5)))
    (hraw : ∀ i, F.reads (some i) ≤ 2)
    (hcompute : ∀ z : Fin 5 → Bool,
      F.eval (fun i => i.elim (H.eval z) z) = canonicalTwoPair z)
    {p q t : Fin 5} (hpq : p ≠ q)
    (hHp : H.reads p = 0) (hHq : H.reads q = 0)
    (hFp : F.reads (some p) = 1) (hFq : F.reads (some q) = 1)
    (z : Fin 5 → Bool)
    (hw : ∀ a b c, canonicalTwoPair (pairProbeRow p q (upd t c z) a b) =
      if c then a || b else a && b) :
    H.eval (upd t false z) ≠ H.eval (upd t true z) := by
  intro he
  let raw (c : Bool) := upd t c z
  let rows (c : Bool) (i : Option (Fin 5)) := i.elim (H.eval (raw c)) (raw c)
  have hwit (c a b : Bool) :
      F.eval (fun i => if i = some p then a else if i = some q then b else rows c i) =
        if c then a || b else a && b := by
    let w := pairProbeRow p q (raw c) a b
    have hh : H.eval w = H.eval (raw c) := by
      apply H.eval_eq_of_agree_reads
      intro i hi
      have hip : i ≠ p := by rintro rfl; omega
      have hiq : i ≠ q := by rintro rfl; omega
      simp [w,pairProbeRow,hip,hiq]
    have hrow : (fun i => if i = some p then a else if i = some q then b else rows c i) =
        fun i => i.elim (H.eval w) w := by
      funext i
      cases i <;> simp [rows,w,pairProbeRow,hh]
    rw [hrow,hcompute]
    exact hw a b c
  have hl := F.and_or_rows_changed_reads (p := some p) (q := some q)
    (by simpa using hpq) hFp hFq rows (fun _ b => b) hwit
  simp only [ite_true,Nat.add_zero] at hl
  have hsub : (Finset.univ.filter (fun i : Option (Fin 5) =>
      i ≠ some p ∧ i ≠ some q ∧ rows false i ≠ rows true i)) ⊆ {some t} := by
    intro i hi
    have hne := (Finset.mem_filter.mp hi).2.2.2
    cases i with
    | none => exact (hne he).elim
    | some j =>
      have hj : j = t := by
        by_contra hn
        exact hne (by simp [rows,raw,upd_ne hn])
      simp [hj]
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := F.reads)
    (fun _ _ _ => Nat.zero_le _)
  simp only [Finset.sum_singleton] at hle
  have := hraw t
  omega

/-- If the shared cone can read only the two repeated inputs, then its
nontrivial output must be their XOR up to sign. -/
theorem canonicalTwoPair_two_repeat_cut_xor
    (H : PairFormula (Fin 5)) (F : PairFormula (Option (Fin 5)))
    {x s p q : Fin 5} (hpq : p ≠ q)
    (hpx : p ≠ x) (hps : p ≠ s)
    (hqx : q ≠ x) (hqs : q ≠ s)
    (hxs : x ≠ s)
    (hn : ¬(p.val < 2 ∧ q.val < 2))
    (hH : ∀ i, i ≠ x → i ≠ s → H.reads i = 0)
    (hHt : ¬Triv (fun z => H.eval z))
    (hcut : F.reads none ≤ 2)
    (hraw : ∀ i, H.reads i + F.reads (some i) ≤ 2)
    (hFp : F.reads (some p) = 1) (hFq : F.reads (some q) = 1)
    (hcompute : ∀ z : Fin 5 → Bool,
      F.eval (fun i => i.elim (H.eval z) z) = canonicalTwoPair z) :
    ∃ k : Bool, ∀ z, H.eval z = xor k (xor (z x) (z s)) := by
  obtain ⟨t,z,hpt,hqt,hw,_⟩ := canonicalTwoPair_nonouter_witness p q hpq hn
  have hw' a b c : canonicalTwoPair (fun i => if i = p then a else if i = q then b else
      if i = t then c else z i) = if c then a || b else a && b := by
    convert hw a b c using 1
    congr 1
    funext i
    simp [pairProbeRow,upd,Function.update_apply]
  have hsplits := canonicalTwoPair_toggler_splits H F hcut hraw hcompute hpq hpt hqt
    (hH p hpx hps) (hH q hqx hqs) hFp hFq z hw'
  have ht : t = x ∨ t = s := by
    by_contra he
    push Not at he
    have := hH t he.1 he.2
    omega
  have hd := canonicalTwoPair_witness_toggles_cut H F (fun i => by have := hraw i; omega)
    hcompute hpq (hH p hpx hps) (hH q hqx hqs) hFp hFq z hw
  let cz (i : Fin 5) := !(z i)
  have hc (a b c : Bool) :
      canonicalTwoPair (pairProbeRow p q (upd t c cz) a b) =
        if c then a || b else a && b := by
    have he : pairProbeRow p q (upd t c cz) a b =
        fun i => !(pairProbeRow p q (upd t (!c) z) (!a) (!b) i) := by
      funext i
      by_cases hip : i = p
      · simp [pairProbeRow,hip]
      by_cases hiq : i = q
      · simp [pairProbeRow,hiq,hpq.symm]
      by_cases hit : i = t
      · subst i; simp [pairProbeRow,hpt.symm,hqt.symm]
      · simp [pairProbeRow,upd_ne hit,hip,hiq,cz]
    rw [he,canonicalTwoPair_compl,hw]
    cases c <;> simp
  have hd' := canonicalTwoPair_witness_toggles_cut H F (fun i => by have := hraw i; omega)
    hcompute hpq (hH p hpx hps) (hH q hqx hqs) hFp hFq cz hc
  let G (a b : Bool) := H.eval (fun i => if i = x then a else if i = s then b else false)
  have hG (w : Fin 5 → Bool) : H.eval w = G (w x) (w s) := by
    apply H.eval_eq_of_agree_reads
    intro i hi
    by_cases hx : i = x
    · subst i; simp
    have he : i = s := by by_contra hh; have := hH i hx hh; omega
    subst i
    simp [hxs.symm]
  have orient (tx other : Fin 5) (hne : tx ≠ other) (K : Bool → Bool → Bool)
      (hK : ∀ w, H.eval w = K (w tx) (w other))
      (d : H.eval (upd tx false z) ≠ H.eval (upd tx true z))
      (d' : H.eval (upd tx false cz) ≠ H.eval (upd tx true cz)) :
      ∃ k : Bool, ∀ w, H.eval w = xor k (xor (w tx) (w other)) := by
    rw [hK,hK] at d d'
    simp [upd_ne hne.symm,cz] at d d'
    have hinj (b : Bool) : K false b ≠ K true b := by
      cases he : z other <;> cases b <;> simp_all
    have hxform (a b : Bool) : K a b = xor (K false b) a := by
      cases a
      · simp
      · have hn := hinj b
        cases h₀ : K false b <;> cases h₁ : K true b <;> simp_all
    have hdiff : K false false ≠ K false true := by
      intro he
      have hconst (b : Bool) : K false b = K false false := by
        cases b
        · rfl
        · exact he.symm
      apply hHt
      have heval : (fun w => H.eval w) = fun w => xor (K false false) (w tx) := by
        funext w
        rw [hK,hxform,hconst]
      rw [heval]
      exact Or.inr ⟨tx,K false false,rfl⟩
    refine ⟨K false false,fun w => ?_⟩
    rw [hK,hxform]
    have hy (b : Bool) : K false b = xor (K false false) b := by
      cases b
      · simp
      · cases h₀ : K false false <;> cases h₁ : K false true <;>
          simp [h₀,h₁] at hdiff ⊢
    rw [hy,Bool.xor_assoc,Bool.xor_comm (w other)]
  rcases ht with ht | ht
  · subst t
    exact orient _ _ hxs G hG hd hd'
  · subst t
    obtain ⟨k,hk⟩ := orient _ _ hxs.symm (fun a b => G b a) hG hd hd'
    exact ⟨k,fun w => by rw [hk,Bool.xor_comm (w s)]⟩

end SortVsCheck
