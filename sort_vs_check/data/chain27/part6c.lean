
/-! ### Assembly -/

theorem Flist_nodup : ∀ F ∈ Flist, F.Nodup := by decide

theorem four8_aux (hs3 : enum 255 okT V3 chk3 6 [] (initC 255 okT V3 V3) [] = true)
    (hs4 : ∀ F ∈ Flist,
      enum 65535 (allowed F) V4 (chk4 F) 7 [] (initC 65535 (allowed F) V4 V4) [] = true)
    (S : Finset (BF 4)) (hS : SL S) (h1 : IsWire S fourInputMin) (h2 : IsWire S fourInputMid)
    (h3 : IsWire S fourInputMax) : 8 ≤ N S := by
  by_contra hlt
  have hN7 : N S ≤ 7 := by omega
  have hlost := lost_one S hS h1
  have hS0 : SL (S.image (r false : BF 4 → BF 3)) := sl_r false hS
  obtain ⟨T4, hG4, hl4, hc41, hc42⟩ := sl_good cfg4 S hS
  obtain ⟨T3, hG3, hl3, hc31, hc32⟩ := sl_good cfg3 _ hS0
  rw [MM4] at hG4
  rw [MM3] at hG3
  have hT3 : T3.length ≤ 6 := by rw [hl3]; omega
  -- the three targets
  have mem3 : ∀ {W : BF 4} {x : Nat}, Rep W x → IsWire S W → x % 2 = 0 →
      ¬Triv (r false W : BF 3) → (x &&& 255) ∈ T3 := by
    intro W x hr hw hz hT
    refine tab_mem cfg3 hc31 (rep_r hr) (isWire_r false hw) hT ?_
    have : x &&& 255 = x % 256 := by
      have := Nat.and_two_pow_sub_one_eq_mod x 8
      simpa using this
    omega
  have nt3 : ∀ {W : BF 4} {x : Nat}, Rep W x → (Nat.beq (nrm 255 (x &&& 255)) 0 ||
      memN (nrm 255 (x &&& 255)) V3) = false → ¬Triv (r false W : BF 3) := by
    intro W x hr hb hT
    have := (triv_iff cfg3 (rep_r hr)).1 hT
    rw [MM3] at this
    rw [hb] at this
    exact absurd this (by simp)
  have t1 : 128 ∈ T3 := mem3 rep_min h1 (by decide) (nt3 rep_min (by decide))
  have t2 : 232 ∈ T3 := mem3 rep_mid h2 (by decide) (nt3 rep_mid (by decide))
  have t3 : 254 ∈ T3 := mem3 rep_max h3 (by decide) (nt3 rep_max (by decide))
  obtain ⟨F, hFl, hF1, hF2⟩ := classify3 T3 hG3 hT3 (by
    intro x hx
    simp only [tgt3, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact t1
    · exact t2
    · exact t3) hs3
  have hmem4 : ∀ {W : BF 4} {x : Nat}, Rep W x → IsWire S W → ¬Triv W → x % 2 = 0 → x ∈ T4 :=
    fun hr hw hT hz => tab_mem cfg4 hc41 hr hw hT hz
  have hv : Viol4 F T4 := by
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro x hx
      simp only [O4, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact hmem4 rep_min h1 not_triv_min (by decide)
      · exact hmem4 rep_mid h2 (fun h => by
          have := (triv_iff cfg4 rep_mid).1 h
          rw [MM4] at this; revert this; decide +kernel) (by decide)
      · exact hmem4 rep_max h3 (fun h => by
          have := (triv_iff cfg4 rep_max).1 h
          rw [MM4] at this; revert this; decide +kernel) (by decide)
    · -- every class has an allowed image
      intro x hx
      obtain ⟨c, hc, hrc⟩ := hc42 x hx
      have hrr : Rep (r false c : BF 3) (x &&& 255) := rep_r hrc
      have hn := rep_r_norm hrc
      by_cases hTr : Triv (r false c : BF 3)
      · have := (triv_iff cfg3 hrr).1 hTr
        rw [MM3] at this
        have : memN (img x) triv3 = true := by
          simpa [img, triv3, memN] using this
        simp [allowed, this]
      · obtain ⟨f, hf, hcf, hcT⟩ := mem_classSet.1 hc
        subst hcf
        have hnn : norm (r false (norm f) : BF 3) = norm (r false f : BF 3) := norm_r_norm false f
        have hTf : ¬Triv (norm (r false f : BF 3)) := by
          rw [← hnn]; exact fun h => hTr (triv_norm.1 h)
        have hcl : norm (r false f : BF 3) ∈ classSet (S.image (r false : BF 4 → BF 3)) :=
          mem_classSet.2 ⟨r false f, Finset.mem_image_of_mem _ hf, rfl, hTf⟩
        obtain ⟨y, hy, hry⟩ := hc31 _ hcl
        rw [← hnn] at hry
        have := rep_ext hry hn
        have hyF := hF1 y hy
        rw [this] at hyF
        simp [allowed, memN_iff, hyF]
    · intro y hy
      have hyT := hF2 y hy
      obtain ⟨c0, hc0, hr0⟩ := hc32 y hyT
      obtain ⟨g0, hg0, hgn, hc0T⟩ := mem_classSet.1 hc0
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hg0
      have hfT : ¬Triv f := fun h => hc0T (hgn ▸ triv_norm.2 (triv_r false h))
      have hcl : norm f ∈ classSet S := mem_classSet.2 ⟨f, hf, rfl, fun h => hfT (triv_norm.1 h)⟩
      obtain ⟨x, hx, hrx⟩ := hc41 _ hcl
      refine ⟨x, hx, ?_⟩
      have hn := rep_r_norm hrx
      rw [norm_r_norm, hgn] at hn
      exact rep_ext hn hr0
  exact noViol4 F (Flist_nodup F hFl) T4 hG4 hv (hs4 F hFl)

end Chain27
end SortVsCheck
