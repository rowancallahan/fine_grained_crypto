
/-! ### Restricting the last variable -/

theorem snocB_bits {i : Nat} (hi : i < 2 ^ 3) : snocB (bitsOf 3 i) false = bitsOf 4 i := by
  funext k
  cases k using Fin.lastCases with
  | last =>
    simp only [snocB_last, bitsOf]
    exact (Nat.testBit_lt_two_pow (by simpa using hi)).symm
  | cast j => simp [bitsOf]

theorem rep_r {f : BF 4} {x : Nat} (h : Rep f x) : Rep (r false f : BF 3) (x &&& 255) := by
  refine ⟨?_, fun i hi => ?_⟩
  · have : (2 : Nat) ^ (2 ^ 3) = 2 ^ 8 := by norm_num
    rw [this]
    exact Nat.and_lt_two_pow x (by norm_num)
  · rw [Nat.testBit_and]
    have h255 : (255 : Nat).testBit i = true := by
      have := Nat.testBit_two_pow_sub_one 8 i
      have e : (2 : Nat) ^ 8 - 1 = 255 := by norm_num
      rw [e] at this
      rw [this]
      simpa using hi
    rw [h255, Bool.and_true, h.2 i (by norm_num at hi ⊢; omega)]
    simp only [r]
    rw [snocB_bits hi]

theorem rep_r_norm {f : BF 4} {x : Nat} (h : Rep f x) :
    Rep (norm (r false f : BF 3)) (img x) := by
  have := rep_norm (rep_r h)
  rw [MM3] at this
  exact this

theorem atom_snoc (p : Fin 4) : Atom (fun y : Fin 3 → Bool => snocB y false p) := by
  cases p using Fin.lastCases with
  | last => exact Or.inl ⟨false, by funext y; exact snocB_last y false⟩
  | cast j => exact Or.inr ⟨j, by funext y; simp⟩

theorem not_triv_min : ¬Triv fourInputMin := fun h => by
  have := (triv_iff cfg4 rep_min).1 h
  rw [MM4] at this
  revert this; decide +kernel

theorem lost_one (S : Finset (BF 4)) (hS : SL S) (h1 : IsWire S fourInputMin) :
    N (S.image (r false : BF 4 → BF 3)) + 1 ≤ N S := by
  have hmem : fourInputMin ∈ S := h1.resolve_left fun h => not_triv_min (atom_triv h)
  have hB := stepB hS (3 : Fin 4) ⟨fourInputMin, hmem, not_triv_min, fun h => by
    have := h ![true, true, false, true] false
    revert this; decide +kernel⟩
  have hle := N_cmp_le (fun y : Fin 3 → Bool => snocB y false) atom_snoc
    (S.image (precomp (upd (3 : Fin 4) false)))
  have e : (S.image (precomp (upd (3 : Fin 4) false))).image
      (precomp (fun y : Fin 3 → Bool => snocB y false)) = S.image (r false : BF 4 → BF 3) := by
    rw [Finset.image_image]
    congr 1
    funext f y
    change f (upd (3 : Fin 4) false (snocB y false)) = f (snocB y false)
    exact congrArg f (upd_eq_self (t := (3 : Fin 4)) (snocB_last y false))
  rw [e] at hle
  omega

theorem tab_mem {n : Nat} {V : List Nat} (cfg : TabCfg n V) {S : Finset (BF n)} {T : List Nat}
    (hc1 : ∀ c ∈ classSet S, ∃ x ∈ T, Rep c x) {W : BF n} {x : Nat} (hr : Rep W x)
    (hw : IsWire S W) (hNT : ¬Triv W) (hz : x % 2 = 0) : x ∈ T := by
  have hW0 : W (fun _ => false) = false := by
    have := hr.2 0 (Nat.two_pow_pos _)
    rw [Nat.testBit_zero] at this
    have e : bitsOf n 0 = fun _ => false := by funext k; simp [bitsOf]
    rw [e] at this
    simpa [hz] using this.symm
  have hn : norm W = W := norm_eq_self_of hW0
  have hmem : W ∈ S := hw.resolve_left fun h => hNT (atom_triv h)
  have hc : W ∈ classSet S := mem_classSet.2 ⟨W, hmem, hn, hNT⟩
  obtain ⟨y, hy, hry⟩ := hc1 W hc
  rw [rep_ext hr hry]
  exact hy

end Chain27
end SortVsCheck
