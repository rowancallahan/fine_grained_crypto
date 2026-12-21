module

public import SortVsCheck.Tiny.Sort22d

/-!
# Assembly: no sorter family with at most eight classes (given the finite checks)
-/

@[expose] public section

namespace SortVsCheck

open Cslib.Circuits
open scoped Classical

namespace Sort22d

open Sort22b Sort22c

theorem code_ok2 {p : ℕ} (hp : p = 0 ∨ p = 2) (c : Bool) (U : List ℕ) (fs : ℕ × ℕ)
    {S : Finset (BF 4)}
    (hrig : ∀ g ∈ S.image (precomp (upd (tv p hp) c)), ¬Triv g →
      ∃ l : ℕ, ∃ r : Bool, g = (fun x => xor r (tbl l x)) ∧ inM U fs.1 l = true)
    {f : BF 4} (hf : f ∈ S) (hfT : ¬Triv f) {n : ℕ} {r : Bool}
    (hfn : f = fun x => xor r (tbl n x)) : bitOk p c U n fs = true := by
  unfold bitOk
  have e : precomp (upd (tv p hp) c) f = fun z => xor r (tbl (Sort22c.rs p c n) z) := by
    rw [← tbl_rs hp c n]
    funext z
    simp only [precomp]
    have h : f (upd (tv p hp) c z) = xor r (tbl n (upd (tv p hp) c z)) :=
      congrFun hfn (upd (tv p hp) c z)
    exact h
  by_cases hT : Triv (precomp (upd (tv p hp) c) f)
  · rw [e, triv_xor_iff] at hT
    simp [rtriv_of_triv hT]
  · obtain ⟨l, r2, hr2, hin⟩ := hrig _ (Finset.mem_image_of_mem _ hf) hT
    have hh : tbl (Sort22c.rs p c n) = fun z => xor (xor r r2) (tbl l z) := by
      funext z
      have h1 : xor r (tbl (Sort22c.rs p c n) z) = xor r2 (tbl l z) := by
        have := congrFun e z
        have h3 := congrFun hr2 z
        rw [← this]; exact h3
      cases r <;> cases r2 <;> cases hh : tbl (Sort22c.rs p c n) z <;> cases hu' : tbl l z <;>
        simp_all
    have hit' : hit (Sort22c.rs p c n) l = true := hit_of_eq hh
    have hk := keyc_of_hit hit'
    unfold inM at hin
    rw [hk]
    simp [hin]

theorem size_le9 {p : ℕ} (hp : p = 0 ∨ p = 2) (c : Bool) {S : Finset (BF 4)} {o : List ℕ}
    (hC : Cover S (o ++ [41120, 64250])) {m : ℕ}
    (hN : m ≤ N (S.image (precomp (upd (tv p hp) c)))) : m + badc p c o ≤ o.length := by
  have hsub : ((S.image (precomp (upd (tv p hp) c))).image norm).filter (fun f => ¬Triv f) ⊆
      cset p c o := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_image] at hx
    obtain ⟨⟨f', ⟨f, hf, rfl⟩, rfl⟩, hxT⟩ := hx
    have hfT : ¬Triv f := fun h => hxT (by
      rw [triv_norm]; exact triv_cmp _ (upd_atom _ c) h)
    obtain ⟨n, hn, r, hr⟩ := hC f hf hfT
    have e : precomp (upd (tv p hp) c) f = fun z => xor r (tbl (Sort22c.rs p c n) z) := by
      rw [← tbl_rs hp c n]
      funext z
      exact congrFun hr (upd (tv p hp) c z)
    rcases List.mem_append.1 hn with hno | hnB
    · have hT : ¬Triv (tbl (Sort22c.rs p c n)) := by
        intro h
        apply hxT
        rw [triv_norm, e]
        exact (triv_xor_iff r).2 h
      have := cset_mem p c hno hT
      have e2 : norm (precomp (upd (tv p hp) c) f) = norm (tbl (Sort22c.rs p c n)) :=
        norm_eq_of_lit (h := tbl (Sort22c.rs p c n)) (r3 := r) (r4 := false) e (by funext x; simp)
      rw [e2]; exact this
    · exfalso
      apply hxT
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hnB
      have htr : Triv (tbl (Sort22c.rs p c n)) := by
        rcases hnB with rfl | rfl
        · exact triv_of_rtriv (rtriv_41120 p c hp)
        · exact triv_of_rtriv (rtriv_64250 p c hp)
      rw [triv_norm, e]
      exact (triv_xor_iff r).2 htr
  have h1 : N (S.image (precomp (upd (tv p hp) c))) ≤ (cset p c o).card :=
    Finset.card_le_card hsub
  have h2 := card_cset p c o
  omega

theorem eight_for_p {p : ℕ} (hp : p = 0 ∨ p = 2) (U0 U1 : List ℕ) (FM0 FM1 : List (ℕ × ℕ))
    (hr0 : gsearchX (indepAdm p false) [Sort22c.rs p false 52800, Sort22c.rs p false 64908]
      (finM U0 FM0) 5 [] = true)
    (hr1 : gsearchX (indepAdm p true) [Sort22c.rs p true 52800, Sort22c.rs p true 64908]
      (finM U1 FM1) 5 [] = true)
    (hpw0 : [Sort22c.rs p false 52800, Sort22c.rs p false 64908].Pairwise
      (fun a b => hit a b = false))
    (hpw1 : [Sort22c.rs p true 52800, Sort22c.rs p true 64908].Pairwise
      (fun a b => hit a b = false))
    (hnt0 : ∀ t ∈ [Sort22c.rs p false 52800, Sort22c.rs p false 64908], ¬Triv (tbl t))
    (hnt1 : ∀ t ∈ [Sort22c.rs p true 52800, Sort22c.rs p true 64908], ¬Triv (tbl t))
    (hM : gm p U0 U1 tgM 8 6 [41120, 64250] (stF p false U0 FM0 [41120, 64250])
      (stF p true U1 FM1 [41120, 64250]) = true)
    {S : Finset (BF 4)} (hS : SL S) (h1 : tbl 41120 ∈ S) (h2 : tbl 52800 ∈ S)
    (h3 : tbl 64250 ∈ S) (h4 : tbl 64908 ∈ S) (hN : N S ≤ 8)
    (hN0 : N (S.image (precomp (upd (tv p hp) false))) ≤ 5)
    (hN1 : N (S.image (precomp (upd (tv p hp) true))) ≤ 5) : False := by
  have hrig : ∀ (c : Bool) (U : List ℕ) (FM : List (ℕ × ℕ)),
      gsearchX (indepAdm p c) [Sort22c.rs p c 52800, Sort22c.rs p c 64908] (finM U FM) 5 [] = true →
      [Sort22c.rs p c 52800, Sort22c.rs p c 64908].Pairwise (fun a b => hit a b = false) →
      (∀ t ∈ [Sort22c.rs p c 52800, Sort22c.rs p c 64908], ¬Triv (tbl t)) →
      N (S.image (precomp (upd (tv p hp) c))) ≤ 5 →
      ∃ fs ∈ FM, fs.2 ≤ N (S.image (precomp (upd (tv p hp) c))) ∧
        ∀ g ∈ S.image (precomp (upd (tv p hp) c)), ¬Triv g →
          ∃ l : ℕ, ∃ r : Bool, g = (fun x => xor r (tbl l x)) ∧ inM U fs.1 l = true := by
    intro c U FM hs hpw hnt hNc
    refine rigid5 hp c _ U FM hpw hs (sl_cmp _ (upd_atom _ c) hS) ?_ ?_ hnt hNc
    · intro f hf
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.1 hf
      exact indep_precomp c c g
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · rw [← tbl_rs hp c]; exact Finset.mem_image_of_mem _ h2
      · rw [← tbl_rs hp c]; exact Finset.mem_image_of_mem _ h4
  obtain ⟨fs0, hfs0, hs0, hR0⟩ := hrig false U0 FM0 hr0 hpw0 hnt0 hN0
  obtain ⟨fs1, hfs1, hs1, hR1⟩ := hrig true U1 FM1 hr1 hpw1 hnt1 hN1
  have hXS : ({fA, fO} : Finset (BF 4)) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · rw [fA_eq]; exact h1
    · rw [fO_eq]; exact h3
  obtain ⟨L, hG, hC, hI, hlen⟩ := cover_exists_gen ({fA, fO} : Finset (BF 4)) [41120, 64250]
    (fun _ => true)
    (by
      intro n hn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl
      · exact ⟨fA, by simp, fA_nt, false, by rw [fA_eq]; funext x; simp⟩
      · exact ⟨fO, by simp, fO_nt, false, by rw [fO_eq]; funext x; simp⟩)
    (by
      intro g hg hgT
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl
      · exact ⟨41120, by simp, false, by rw [fA_eq]; funext x; simp⟩
      · exact ⟨64250, by simp, false, by rw [fO_eq]; funext x; simp⟩)
    (by simpa using two_le_N_AO) hS (fun _ _ _ _ _ _ => rfl)
  rw [Finset.union_eq_left.2 hXS] at hlen
  obtain ⟨o, rfl⟩ := genA_decomp hG
  obtain ⟨o', hG', hcan, hmem, hl⟩ := canon_exists [41120, 64250] (fun _ => true) 2 (by simp) hG
  have hol : o'.length + 2 ≤ 8 := by
    have : (o ++ [41120, 64250]).length = o.length + 2 := by simp
    omega
  have hC' : Cover S (o' ++ [41120, 64250]) := by
    intro g hg hgT
    obtain ⟨n, hn, r, hr⟩ := hC g hg hgT
    refine ⟨n, ?_, r, hr⟩
    rcases List.mem_append.1 hn with hn | hn
    · exact List.mem_append_left _ ((hmem n).2 hn)
    · exact List.mem_append_right _ hn
  have hu : uncT tgM (o' ++ [41120, 64250]) = [] := by
    unfold uncT
    rw [List.filter_eq_nil_iff]
    intro t ht
    have hcov : ∀ t, tbl t ∈ S → ¬Triv (tbl t) → (o' ++ [41120, 64250]).any (hit t) = true := by
      intro t htS hnt
      obtain ⟨n, hn, r, hr⟩ := hC' _ htS hnt
      exact List.any_eq_true.2 ⟨n, hn, hit_of_eq hr⟩
    have : (o' ++ [41120, 64250]).any (hit t) = true := by
      unfold tgM at ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact hcov _ h1 nt_41120
      · exact hcov _ h2 nt_52800
      · exact hcov _ h3 nt_64250
      · exact hcov _ h4 nt_64908
    simp [this]
  have hpw : tgM.Pairwise (fun a b => hit a b = false) := by unfold tgM; decide +kernel
  have hbit : ∀ (c : Bool) (U : List ℕ) (fs : ℕ × ℕ),
      (∀ g ∈ S.image (precomp (upd (tv p hp) c)), ¬Triv g →
        ∃ l : ℕ, ∃ r : Bool, g = (fun x => xor r (tbl l x)) ∧ inM U fs.1 l = true) →
      ∀ n ∈ o' ++ [41120, 64250], bitOk p c U n fs = true := by
    intro c U fs hr n hn
    rcases List.mem_append.1 hn with hn | hn
    · obtain ⟨g, hg, hgT, r, hr'⟩ := hI n (List.mem_append_left _ ((hmem n).1 hn))
      rw [Finset.union_eq_left.2 hXS] at hg
      exact code_ok2 hp c U fs hr hg hgT hr'
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      unfold bitOk
      rcases hn with rfl | rfl
      · simp [rtriv_41120 p c hp]
      · simp [rtriv_64250 p c hp]
  have hP : okS p 8 (o' ++ [41120, 64250]) (stF p false U0 FM0 (o' ++ [41120, 64250]))
      (stF p true U1 FM1 (o' ++ [41120, 64250])) = true := by
    unfold okS
    have e : (o' ++ [41120, 64250]).take ((o' ++ [41120, 64250]).length - 2) = o' := by
      have e : (o' ++ [41120, 64250]).length - 2 = o'.length := by simp
      rw [e]; exact List.take_left' rfl
    rw [e]
    simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq]
    refine ⟨⟨fs0, mem_stF p false U0 FM0 fs0 hfs0 _ (hbit false U0 fs0 hR0), ?_⟩,
      ⟨fs1, mem_stF p true U1 FM1 fs1 hfs1 _ (hbit true U1 fs1 hR1), ?_⟩⟩
    · have := size_le9 hp false hC' hs0; omega
    · have := size_le9 hp true hC' hs1; omega
  exact gm_cover p U0 U1 FM0 FM1 tgM hpw 8 (by norm_num) hM hG' hcan hP (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) hu

end Sort22d
end SortVsCheck
