module

public import SortVsCheck.AstraPairResynthesis

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits
open scoped Classical

theorem Ch.restrict_single_count {ω : ℕ} (hω : 2 ≤ ω) {m : ℕ} (v : Fin m) {f : BF m} {n s : ℕ}
    (h : Ch ω f n s) :
    ∃ c n' s', Ch ω (fixv v c f) n' s' ∧ n ≤ n' + (ω - 1) ∧ s' ≤ s + 1 ∧
      (Cst (fixv v c f) → ∀ c', Cst (fixv v c' f)) := by
  induction h with
  | triv hT =>
    exact ⟨false, 0, 0, Ch.triv (triv_cmp _ (upd_atom v false) hT), by omega, by omega,
      triv_fixv_cst hT v false⟩
  | @single y b d R n s hC hI h' ih =>
    by_cases hvy : v = y
    · subst hvy
      refine ⟨xor b d, n, s, ?_, by omega, by omega, ?_⟩
      · rw [sgl_fix_self hI]; exact h'
      · rw [sgl_fix_self hI]; exact fun h => absurd h hC
    · obtain ⟨c, n', s', h1, h2, hs, h3⟩ := ih
      by_cases hCst : Cst (fixv v c R)
      · have hall := h3 hCst
        have hn0 : n = 0 := h'.cst_all (by omega) v hall
        have hRT : Triv R := triv_of_cst_all v hall
        obtain ⟨z0, hz0⟩ := exists_val hC d
        have e1 : fixv v (z0 v) R = fun _ => d := by
          obtain ⟨k, hk⟩ := hall (z0 v)
          have h2 := congrFun hk z0
          have h3 : upd v (z0 v) z0 = z0 := upd_eq_self rfl
          simp only [precomp, h3, hz0] at h2
          rw [hk, h2]
        refine ⟨z0 v, 0, 0, ?_, by omega, by omega, ?_⟩
        · have : fixv v (z0 v) (sgl y b d R) = litv y b := by
            rw [sgl_fix_other hvy, e1]
            funext z
            simp only [sgl, litv]
            cases hz : (xor b (z y)) <;> cases d <;> simp
          rw [this]
          exact Ch.triv (Or.inr ⟨y, b, rfl⟩)
        · intro hc
          exfalso
          have : fixv v (z0 v) (sgl y b d R) = litv y b := by
            rw [sgl_fix_other hvy, e1]
            funext z
            simp only [sgl, litv]
            cases hz : (xor b (z y)) <;> cases d <;> simp
          rw [this] at hc
          obtain ⟨k, hk⟩ := hc
          have h1 := congrFun hk (fun _ => false)
          have h2 := congrFun hk (fun _ => true)
          simp only [litv] at h1 h2
          cases b <;> simp_all
      · refine ⟨c, n' + 1, s' + 1, ?_, by omega, by omega, ?_⟩
        · rw [sgl_fix_other hvy]
          exact Ch.single hCst (indep_fixv (Ne.symm hvy) c hI) h1
        · intro hc
          exfalso
          have hh : Ch ω (fixv v c (sgl y b d R)) (n' + 1) (s' + 1) := by
            rw [sgl_fix_other hvy]
            exact Ch.single hCst (indep_fixv (Ne.symm hvy) c hI) h1
          exact hh.not_triv (by omega) (by omega) (Or.inl hc)
  | @pair a b pa pb R n s hab hC hIa hIb h' ih =>
    by_cases hva : v = a
    · subst hva
      refine ⟨false, n + 1, s + 1, ?_, by omega, by omega, ?_⟩
      · rw [prl_fix_a hab hIa]; exact Ch.single hC hIb h'
      · intro hc
        exact absurd (Or.inl hc) (by rw [prl_fix_a hab hIa]; exact sgl_not_triv hC hIb _ _)
    by_cases hvb : v = b
    · subst hvb
      refine ⟨false, n + 1, s + 1, ?_, by omega, by omega, ?_⟩
      · rw [prl_fix_b hab hIb]; exact Ch.single hC hIa h'
      · intro hc
        exact absurd (Or.inl hc) (by rw [prl_fix_b hab hIb]; exact sgl_not_triv hC hIa _ _)
    obtain ⟨c, n', s', h1, h2, hs, h3⟩ := ih
    by_cases hCst : Cst (fixv v c R)
    · have hall := h3 hCst
      have hn0 : n = 0 := h'.cst_all (by omega) v hall
      obtain ⟨k, hk⟩ := hCst
      have e : fixv v c (prl a b pa pb R) = sgl a (!pa) (!k) (litv b pb) := by
        rw [prl_fix_other hva hvb, hk]; exact prl_cst pa pb k
      have hC' : ¬Cst (litv b pb) := by
        rintro ⟨k', hk'⟩
        have h1 := congrFun hk' (fun _ => false)
        have h2 := congrFun hk' (fun _ => true)
        simp only [litv] at h1 h2
        cases pb <;> simp_all
      have hI' : IndepOf a (litv b pb) := by
        intro z c'; simp [litv, upd_ne hab.symm]
      refine ⟨c, 1, 1, ?_, by omega, by omega, ?_⟩
      · rw [e]; exact Ch.single hC' hI' (Ch.triv (Or.inr ⟨b, pb, rfl⟩))
      · intro hc
        rw [e] at hc
        exact absurd (Or.inl hc) (sgl_not_triv hC' hI' _ _)
    · refine ⟨c, n' + ω, s', ?_, by omega, by omega, ?_⟩
      · rw [prl_fix_other hva hvb]
        exact Ch.pair hab hCst (indep_fixv (Ne.symm hva) c hIa)
          (indep_fixv (Ne.symm hvb) c hIb) h1
      · intro hc
        exfalso
        have hh : Ch ω (fixv v c (prl a b pa pb R)) (n' + ω) s' := by
          rw [prl_fix_other hva hvb]
          exact Ch.pair hab hCst (indep_fixv (Ne.symm hva) c hIa)
            (indep_fixv (Ne.symm hvb) c hIb) h1
        exact hh.not_triv (by omega) (by omega) (Or.inl hc)

theorem Ch.remove_single_count {ω : ℕ} (hω : 1 ≤ ω) {m : ℕ} {f : BF m} {n s : ℕ} (h : Ch ω f n s)
    (hs : 1 ≤ s) :
    ∃ x c n' s', ¬IndepOf x f ∧ Ch ω (fixv x c f) n' s' ∧ n' + 1 = n ∧ s' + 1 = s ∧ ¬Cst (fixv x c f) := by
  induction h with
  | triv _ => omega
  | @single y b d R n s hC hI h' ih =>
    refine ⟨y, xor b d, n, s, sgl_dep_self hC hI b d, ?_, rfl, rfl, ?_⟩
    · rw [sgl_fix_self hI]; exact h'
    · rw [sgl_fix_self hI]; exact hC
  | @pair a b pa pb R n s hab hC hIa hIb h' ih =>
    obtain ⟨x, c, n', s', hdep, h1, hn, hs', hnc⟩ := ih hs
    have hxa : x ≠ a := fun e => hdep (e ▸ hIa)
    have hxb : x ≠ b := fun e => hdep (e ▸ hIb)
    have hh : Ch ω (fixv x c (prl a b pa pb R)) (n' + ω) s' := by
      rw [prl_fix_other hxa hxb]
      exact Ch.pair hab hnc (indep_fixv (Ne.symm hxa) c hIa) (indep_fixv (Ne.symm hxb) c hIb) h1
    refine ⟨x, c, n' + ω, s', prl_dep_other hab hxa hxb hIa hIb pa pb hdep, hh, by omega, hs', ?_⟩
    exact fun hc => hh.not_triv (by omega) (by omega) (Or.inl hc)

private theorem ch_three_weight_mod {m : ℕ} {f : BF m} {n s : ℕ}
    (h : Ch 3 f n s) : n % 3 = s % 3 := by
  induction h <;> omega

private theorem ch_three_one_pair {m : ℕ} {f : BF m} (h : Ch 3 f 3 0) :
    Ch 4 f 4 0 := by
  cases h with
  | pair hab hC ha hb hR =>
    cases hR with
    | triv ht => exact Ch.pair hab hC ha hb (Ch.triv ht)

/-- Any lower bound on a pure base with `r` pairs propagates its additive
bonus to all chains containing at least `r` pairs. -/
theorem ch_lower_of_pure_pair_base {r d : ℕ}
    (base : ∀ {m : ℕ} {f : BF m} {S : Finset (BF m)},
      Ch 3 f (3*r) 0 → SL S → IsWire S f → 3*r+d ≤ N S) {m : ℕ} : ∀ (k : ℕ) (S : Finset (BF m)), N S ≤ k → SL S →
    ∀ (f : BF m) (n s : ℕ), Ch 3 f n s → IsWire S f → s + 3*r ≤ n → n + d ≤ N S := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro S hk hS f n s h hW hsn
  by_cases hn : n = 0
  · have h0 : s = 0 ∧ r = 0 := by omega
    obtain ⟨rfl,rfl⟩ := h0
    subst n
    exact base h hS hW
  have hfT : ¬Triv f := h.not_triv (by norm_num) (by omega)
  have hf : f ∈ S := hW.resolve_left fun ha => hfT (atom_triv ha)
  have step : ∀ (t : Fin m) (c : Bool) (j n' s' : ℕ), 1 ≤ j →
      N (S.image (precomp (upd t c))) + j ≤ N S → Ch 3 (fixv t c f) n' s' → n ≤ n' + j → s' + 3*r ≤ n' →
      n + d ≤ N S := by
    intro t c j n' s' hj hkill h' hnj hpair
    have := ih (N (S.image (precomp (upd t c)))) (by omega) _ le_rfl
      (sl_cmp _ (upd_atom t c) hS) _ _ _ h' (isWire_cmp _ (upd_atom t c) hW) hpair
    omega
  by_cases hs : 1 ≤ s
  · obtain ⟨x, c, n', s', hdep, h1, hn', hs', hnc⟩ := h.remove_single_count (by norm_num) hs
    exact step x c 1 n' s' le_rfl (kill_one hS x c ⟨f, hf, hfT, hdep⟩) h1 (by omega) (by omega)
  have hs0 : s = 0 := by omega
  by_cases hn3 : n = 3*r
  · subst n s
    exact base h hS hW
  have hm := ch_three_weight_mod h
  have hn6 : 3*r+3 ≤ n := by omega
  obtain ⟨x, y, hxy, G, hg, hgT, hd⟩ := dichotomy hS hf hfT
  rcases hd with ⟨t, _, hk2⟩ | hfac
  · obtain ⟨c, n', s', h1, h2, hcount, _⟩ := h.restrict_single_count (by norm_num : 2 ≤ 3) t
    exact step t c 2 n' s' (by norm_num) (hk2 c) h1 (by omega) (by omega)
  · by_cases hIx : IndepOf x f
    · have hkill := kill_one hS x false ⟨_, hg, hgT, gate_dep_x hxy G hgT⟩
      have e : fixv x false f = f := indep_self_fixv false hIx
      exact step x false 1 n s le_rfl hkill (by rw [e]; exact h) (by omega) hsn
    · by_cases hIy : IndepOf y f
      · have hkill := kill_one hS y false ⟨_, hg, hgT, gate_dep_y hxy G hgT⟩
        have e : fixv y false f = f := indep_self_fixv false hIy
        exact step y false 1 n s le_rfl hkill (by rw [e]; exact h) (by omega) hsn
      · exact absurd (hfac f hf hfT)
          (not_fac_of_threeSub hxy G (h.threeSub (by norm_num) hs0 (by omega) x y hxy hIx hIy))

/-- The one-pair base adds one class to every chain containing a pair. -/
theorem ch_lower_pair_bonus {m : ℕ} (k : ℕ) (S : Finset (BF m)) (hk : N S ≤ k)
    (hS : SL S) (f : BF m) (n s : ℕ) (h : Ch 3 f n s) (hW : IsWire S f)
    (hsn : s < n) : n + 1 ≤ N S := by
  have hm := ch_three_weight_mod h
  exact ch_lower_of_pure_pair_base (r := 1) (d := 1)
    (fun hf hs hw => ch_one_pair_four (ch_three_one_pair hf) hs hw)
    k S hk hS f n s h hW (by omega)

/-- Every comparator of width at least two needs one class beyond the
weight-three chain bound. -/
theorem cmp_size_ge_three_bonus {w : ℕ} (hw : 2 ≤ w) (C : Circuit (fullSignature 2 Bool) (2 * w) 1)
    (hC : ComputesLE w C) : 3 * w - 1 ≤ C.size := by
  obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
  have hSL := sl_gateSet C.program B2 (fanInAtMost_two_full C.program)
  have hW : IsWire (gateSet C.program B2) (LE (w' + 1)) := by
    have e : (LE (w' + 1)) = C.program.wireFunction B2 (C.outputs 0) := by
      funext z; exact (hC z).symm
    rw [e]; exact isWire_wireFunction _ _ _
  have h1 := ch_lower_pair_bonus _ _ le_rfl hSL _ _ _ (ch_LE w') hW (by omega)
  have hc : (gateSet C.program B2).card ≤ C.size := by
    simpa [gateSet] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin C.size)))
      (f := fun j => C.program.gateFunction B2 j))
  have := (N_le_card (gateSet C.program B2)).trans hc
  omega

/-- A pure two-pair lower bound of eight classes implies a `3*w` bound
at every comparator width at least three. -/
theorem cmp_size_ge_three_of_two_pair_base
    (base : ∀ {m : ℕ} {f : BF m} {S : Finset (BF m)},
      Ch 3 f 6 0 → SL S → IsWire S f → 8 ≤ N S)
    {w : ℕ} (hw : 3 ≤ w) (C : Circuit (fullSignature 2 Bool) (2*w) 1)
    (hC : ComputesLE w C) : 3*w ≤ C.size := by
  obtain ⟨v,rfl⟩ : ∃ v, w = v+1 := ⟨w-1,by omega⟩
  let S := gateSet C.program B2
  have hS : SL S := sl_gateSet C.program B2 (fanInAtMost_two_full C.program)
  have hW : IsWire S (LE (v+1)) := by
    have e : LE (v+1) = C.program.wireFunction B2 (C.outputs 0) := by
      funext z
      exact (hC z).symm
    rw [e]
    exact isWire_wireFunction _ _ _
  have h := ch_lower_of_pure_pair_base (r := 2) (d := 2)
    (fun hf hs hw => base hf hs hw) _ _ le_rfl hS _ _ _ (ch_LE v) hW (by omega)
  have hsize : N S ≤ C.size := (N_le_card S).trans
    (by simpa [S,gateSet] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin C.size)))))
  omega

end SortVsCheck
